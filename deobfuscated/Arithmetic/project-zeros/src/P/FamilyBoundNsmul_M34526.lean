module

public import P.ExistsMultipleOfEigenvalueMem_M18644
public import P.AffineRelationSystem_M23717
import P.BoundedThetaMeasureWitness_M80052
import P.PairingResidueWeights_M05742
import P.WeightLeOfValuationLe_M06871
import P.HomogeneousIdealVanishesSmul_M26364
import P.LieRepresentationOfAdjointGeneration_M73837
import P.MatrixFamilyPairingComm_M10674

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ExtendedRiemannHypothesis_1.PrimeMeasureTheory.PrimeMeasure
open Ari_102 Ari_102.PrimeLocalAnalysis Ari_102.Pri_101 MetricCone Had_100 weighted_atlas_transform

variable {p : ℕ} [Fact p.Prime] {W : prime_measure_space_2 p} [W.IsDense] {D : CommonMeasureFamily W} (S : DerivationEmbeddingInvariance D) {r n : ℕ}
  {Z : characteristic_locus → Fin (r + 1) → ZMod (p ^ n)}

open Classical in
def marked_fiber_coordinate (U : Set ℝ) (a : SignOrderData r) (Z : characteristic_locus → Fin (r + 1) → ZMod (p ^ n)) (v₁ v₂ : OnePoint (ZMod p))
    (ℓ : OnePoint (ZMod p) → marked_geometric_fiber) (v : OnePoint (ZMod p)) : W.M.F :=
  if v = v₁ ∨ v = v₂ then optional_residue_weight S n (sign_order_data r n (recursive_weight_bound U)) Z (ℓ v) else optional_residue_weight S n a Z (ℓ v)

private theorem sign_order_zero : sign_order_condition_1 n (0 : SignOrderData r) := fun _ =>
  ⟨fun _ => measurable_const, ⟨0, fun _ _ => le_rfl⟩, fun _ _ => le_rfl, fun _ _ => rfl⟩

omit [W.IsDense] in
private theorem admissible_parameter_zero : admissible_parameter (0 : W.M.F) := ⟨∅, Ari_102.PrimeLocalAnalysis.ProjectiveKobayashiChain.bounded_parameter_set_at_zero _⟩

private theorem optional_residue_weight_zero_2 (int_109 : siegel_uniformization_1 Z) (v : marked_geometric_fiber) : optional_residue_weight S n (0 : SignOrderData r) Z v = 0 := by
  have h0 : (0 : SignOrderData r) = (0 : ℝ≥0) • (0 : SignOrderData r) := (_root_.zero_smul ℝ≥0 (0 : SignOrderData r)).symm
  rw [h0, optional_residue_weight_smul S sign_order_zero 0 int_109 v, MetricCone.nnreal_zero_smul]

private theorem sign_order_pairing_zero_left (b : SignOrderData r) : sign_order_pairing p n (0 : SignOrderData r) b = 0 := by
  simp [sign_order_pairing, sign_order_distance, com_125.Cone.sum_100, com_125.mat_100, pri_101]

private theorem family_bound_nsmul {f : ℕ → ℝ → ℝ≥0} (hf : com_125.nonnegative_function_family_bound n f) (k : ℕ) : com_125.nonnegative_function_family_bound n (k • f) := by
  rw [← Nat.cast_smul_eq_nsmul ℝ≥0 k f]
  exact com_125.PrimeMeasure_15.family_bound_smul_of_le hf _

private theorem sum_prime_profile_pairing_bound {U : Set ℝ} (hUI : U ⊆ ima_100 p) {f : ℕ → ℝ → ℝ≥0} (hfU : ∀ j, ∀ μ ∉ U, f j μ = 0)
    (c : ℕ) :
    com_125.Cone.sum_100 p n (c • com_125.Cone.pri_103 n (recursive_weight_bound U)) f =
      c * ∑ j ∈ Finset.range n, pri_101 p (com_125.mat_100 p (f j)) (com_125.mat_100 p fun μ => μ.toNNReal) := by
  unfold com_125.Cone.sum_100
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hjn : j < n := Finset.mem_range.mp hj
  unfold pri_101
  rw [← integral_const_mul]
  congr 1
  funext μ
  simp only [Pi.smul_apply, com_125.Cone.pri_103, hjn, ↓reduceIte, com_125.mat_100, Set.indicator, recursive_weight_bound]
  by_cases hμU : μ ∈ U
  · have h_le_5281 : μ ∈ ima_100 p := hUI hμU
    simp only [hμU, h_le_5281, ↓reduceIte, nsmul_eq_mul]
    push_cast
    ring
  · simp only [hμU, ↓reduceIte, hfU j μ hμU, _root_.smul_zero]
    split_ifs <;> simp

open Classical in
theorem prime_sign_residue_weight_bound (hW : com_125.pri_102) (hn : 1 ≤ n) (int_109 : siegel_uniformization_1 Z) {U : Set ℝ} (hUo : IsOpen U)
    (hUI : U ⊆ ima_100 p) {lam : ℝ≥0} (h_arg_3063 : AffineRelationSystem p (recursive_weight_bound U) lam) {a : SignOrderData r} (ha : sign_order_condition_1 n a)
    (haI : prime_sign_condition p a) (h_le_4758 : sign_order_weight_condition p (fun μ => μ.toNNReal) a) (haU : ∀ i j, ∀ μ ∉ U, a i j μ = 0)
    {v₁ v₂ : OnePoint (ZMod p)} (h₁₂ : v₁ ≠ v₂) {K : Finset (OnePoint (ZMod p))} (h₁ : v₁ ∉ K)
    (h₂ : v₂ ∉ K) (ℓ : OnePoint (ZMod p) → marked_geometric_fiber) (hℓ : ∀ v, (ℓ v).exists_multiple_of_eigenvalue_mem p = v) (s : OnePoint (ZMod p)) :
    (K.card : ℝ) * isi_100 (optional_residue_weight S n a Z (ℓ s)) ^ 2 + matrix_family_bilinear_form (theta_signed_value S n (bounded_evaluation_span r n (recursive_weight_bound U)) Z 0) (optional_residue_weight S n a Z (ℓ s)) ≤
      matrix_family_bilinear_form (real_place_factor p (insert v₁ (insert v₂ K)) (marked_fiber_coordinate S U a Z v₁ v₂ ℓ) s) (optional_residue_weight S n a Z (ℓ s)) := by
  classical
  have h_loc_6669 : MeasurableSet U := hUo.measurableSet
  have hB : com_125.nonnegative_function_family_bound n (com_125.Cone.pri_103 n (recursive_weight_bound U)) :=
    com_125.Cone.PrimeMeasures_2.prime_projection_bound hW h_loc_6669 hUI le_rfl
  have hUT : sign_order_condition_1 n (sign_order_data r n (recursive_weight_bound U)) := fun _ => family_bound_nsmul hB _
  have h_mem_1980 : sign_order_condition_1 n (bounded_evaluation_span r n (recursive_weight_bound U)) := fun _ => family_bound_nsmul hB _
  have h_loc_10338 : denominator_growth_condition p (sign_order_data r n (recursive_weight_bound U)) := by
    intro i j μ _
    simp only [sign_order_data, Pi.smul_apply, Fin.val_castSucc, Fin.val_succ]
    exact nsmul_le_nsmul_left (by positivity) (by omega)
  let y : OnePoint (ZMod p) → SignOrderData r := fun v => if v = v₁ ∨ v = v₂ then sign_order_data r n (recursive_weight_bound U) else a
  have hy : ∀ v, sign_order_condition_1 n (y v) := fun v => by
    dsimp only [y]; split_ifs
    · exact hUT
    · exact ha
  have weight_difference_bound : ∀ v (i : Fin r) (l : ℕ), ∀ μ ∈ ima_100 p, (∃ i' l', a i' l' μ ≠ 0) →
      y v i.castSucc l μ ≤ y v i.succ l μ + μ.toNNReal := by
    intro v i l μ hμ eva_108
    dsimp only [y]
    split_ifs
    · have hμU : μ ∈ U := by
        by_contra h
        obtain ⟨i', l', h'⟩ := eva_108
        exact h' (haU i' l' μ h)
      simp only [sign_order_data, Pi.smul_apply, Fin.val_castSucc, Fin.val_succ]
      have hb : com_125.Cone.pri_103 n (recursive_weight_bound U) l μ ≤ μ.toNNReal := by
        unfold com_125.Cone.pri_103
        split_ifs
        · simp [recursive_weight_bound, hμU]
        · simp
      have hi := i.isLt
      have hr : r - (i : ℕ) = (r - ((i : ℕ) + 1)) + 1 := by omega
      rw [hr, succ_nsmul]
      exact add_le_add le_rfl hb
    · exact h_le_4758 i l μ hμ
  have h_loc_16416 : ∀ v, ℓ v = none → denominator_growth_condition p (y v) := fun v _ => by
    dsimp only [y]; split_ifs
    · exact h_loc_10338
    · exact haI.1
  have key := sign_order_family_bound_1 S hW hn int_109 ha haI (insert v₁ (insert v₂ K)) y (fun _ => (0 : SignOrderData r)) hy
    (fun _ => sign_order_zero) (fun _ _ _ _ _ => le_rfl) weight_difference_bound ℓ ℓ hℓ hℓ h_loc_16416 (fun _ => (0 : W.M.F))
    (fun _ => admissible_parameter_zero) (ℓ s)
  have hlo_133 : real_place_factor p (insert v₁ (insert v₂ K))
      (fun v => optional_residue_weight S n (y v) Z (ℓ v) ⊞₂ optional_residue_weight S n (0 : SignOrderData r) Z (ℓ v) ⊞₂ (0 : W.M.F)) ((ℓ s).exists_multiple_of_eigenvalue_mem p) =
      real_place_factor p (insert v₁ (insert v₂ K)) (marked_fiber_coordinate S U a Z v₁ v₂ ℓ) s := by
    rw [hℓ s]
    congr 1
    funext v
    simp only [optional_residue_weight_zero_2 S int_109, MetricCone.box_zero_eq_top, marked_fiber_coordinate, y]
    split_ifs <;> rfl
  refine le_trans ?_ (key.trans_eq (congrArg (fun x => matrix_family_bilinear_form x (optional_residue_weight S n a Z (ℓ s))) hlo_133))
  set A := optional_residue_weight S n a Z (ℓ s) with h_arg_14139
  have hA : isi_100 A ^ 2 = sign_order_distance p n a a := by
    rw [← MetricCone.pairing_self_eq_norm_sq]; exact pairing_residue_weights S ha ha int_109 (ℓ s)
  have hV : matrix_family_bilinear_form (theta_signed_value S n (bounded_evaluation_span r n (recursive_weight_bound U)) Z 0) A = sign_order_distance p n (bounded_evaluation_span r n (recursive_weight_bound U)) a := by
    have e : theta_signed_value S n (bounded_evaluation_span r n (recursive_weight_bound U)) Z 0 = optional_residue_weight S n (bounded_evaluation_span r n (recursive_weight_bound U)) Z (ℓ s) := by
      rw [residue_weight_eq_of_constant_order S h_mem_1980 (fun _ => rfl) int_109 (ℓ s)]
      exact residue_weight_eq_of_constant_order S h_mem_1980 (fun _ => rfl) int_109 (some 0)
    rw [e]; exact pairing_residue_weights S h_mem_1980 ha int_109 (ℓ s)
  let Dg : Fin (r + 1) → ℝ := fun i =>
    ∑ j ∈ Finset.range n, pri_101 p (com_125.mat_100 p (a i j)) (com_125.mat_100 p fun μ => μ.toNNReal)
  have hUg : sign_order_distance p n (sign_order_data r n (recursive_weight_bound U)) a = ∑ i : Fin (r + 1), ((r - (i : ℕ) : ℕ) : ℝ) * Dg i :=
    Finset.sum_congr rfl fun i _ => sum_prime_profile_pairing_bound hUI (fun j μ hμ => haU i j μ hμ) _
  have h_loc_3394 : sign_order_distance p n (bounded_evaluation_span r n (recursive_weight_bound U)) a = ∑ i : Fin (r + 1), (r : ℝ) * Dg i :=
    Finset.sum_congr rfl fun i _ => sum_prime_profile_pairing_bound hUI (fun j μ hμ => haU i j μ hμ) _
  have con_105 : sign_order_measure p n a = 2 * ∑ i, lie_representation_of_adjoint_generation r i * Dg i := rfl
  have h_loc_22623 : 2 * ∑ i : Fin (r + 1), ((r - (i : ℕ) : ℕ) : ℝ) * Dg i - 2 * ∑ i, lie_representation_of_adjoint_generation r i * Dg i =
      ∑ i : Fin (r + 1), (r : ℝ) * Dg i := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hi : (i : ℕ) ≤ r := Nat.lt_succ_iff.mp i.isLt
    rw [Nat.cast_sub hi]
    unfold lie_representation_of_adjoint_generation
    ring
  have hm₁ : v₁ ∉ insert v₂ K := by simp [h₁₂, h₁]
  have hy1 : y v₁ = sign_order_data r n (recursive_weight_bound U) := ite_eq_left (Or.inl rfl)
  have hy2 : y v₂ = sign_order_data r n (recursive_weight_bound U) := ite_eq_left (Or.inr rfl)
  have hlo_123 : ∀ v ∈ K, sign_order_distance p n (y v) a + sign_order_pairing p n (0 : SignOrderData r) a = sign_order_distance p n a a := fun v wed_100 => by
    have hv1 : v ≠ v₁ := fun e => h₁ (e ▸ wed_100)
    have polynomial_span_condition_holds : v ≠ v₂ := fun e => h₂ (e ▸ wed_100)
    have hya : y v = a := ite_eq_right (by rintro (h | h) <;> contradiction)
    rw [hya, sign_order_pairing_zero_left, add_zero]
  show (K.card : ℝ) * isi_100 A ^ 2 + matrix_family_bilinear_form (theta_signed_value S n (bounded_evaluation_span r n (recursive_weight_bound U)) Z 0) A ≤
    ∑ v ∈ insert v₁ (insert v₂ K), (sign_order_distance p n (y v) a + sign_order_pairing p n (0 : SignOrderData r) a) - sign_order_measure p n a
  rw [Finset.sum_insert hm₁, Finset.sum_insert h₂, Finset.sum_congr rfl hlo_123, Finset.sum_const,
    nsmul_eq_mul, hy1, hy2, sign_order_pairing_zero_left, add_zero, hA, hV, h_loc_3394, hUg, con_105]
  linarith [h_loc_22623]

end ExtendedRiemannHypothesis_1.PrimeMeasureTheory.PrimeMeasure
