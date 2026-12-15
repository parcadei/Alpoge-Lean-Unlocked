module

public import P.PairingResidueWeights_M05742
public import P.SubmodulePreorder_M44948
public import P.CoordinateRelationBound_M38064
public import P.LieWordBoundOfInjectiveSumElim_M72246
public import P.ExistsAuxiliaryPolynomialDegreeBound_M61085
public import P.NegSignWeightBound_M02435
public import P.ConstantRadiusFamilyEstimate_M39815
public import P.IntervalWeightSequenceApply_M47051
public import P.DistLeOfObservableFamilyClose_M80661

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section

namespace ExtendedRiemannHypothesis_1.PrimeMeasureTheory.PrimeMeasureBounds_3

theorem exists_derivative_valuation_step (f : ℕ → ℝ) (i : ℕ) : ∀ n, i ≤ n →
    ∑ j ∈ Finset.range n, (if i ≤ j then f j - f (j + 1) else 0) = f i - f n
  | 0, h => by
    obtain rfl : i = 0 := by omega
    simp
  | n + 1, h => by
    rcases Nat.lt_or_ge i (n + 1) with h' | h'
    · rw [Finset.sum_range_succ, exists_derivative_valuation_step f i n (by omega), if_pos (by omega)]
      ring
    · obtain rfl : i = n + 1 := by omega
      rw [Finset.sum_eq_zero fun j hj => if_neg (by simp only [Finset.mem_range] at hj; omega)]
      ring

theorem lie_102 {n j k : ℕ} (hj : j < n) (hk : k < n) :
    ((min j k : ℕ) : ℝ) + 1 = ∑ i ∈ Finset.range n, if i ≤ j then (if i ≤ k then (1 : ℝ) else 0) else 0 := by
  have e : ∀ i, (if i ≤ j then (if i ≤ k then (1 : ℝ) else 0) else 0) = if i ≤ min j k then 1 else 0 := by
    intro i
    by_cases h1 : i ≤ j <;> by_cases h2 : i ≤ k <;> simp [h1, h2, le_min_iff]
  simp only [e]
  rw [Finset.sum_boole]
  have : (Finset.range n).filter (fun i => i ≤ min j k) = Finset.range (min j k + 1) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_range]
    omega
  rw [this, Finset.card_range]
  push_cast
  ring

theorem abel (n : ℕ) (f g : ℕ → ℝ) (pairing_neg_left : f n = 0) (hgn : g n = 0) :
    ∑ j ∈ Finset.range n, ∑ k ∈ Finset.range n,
      (f j - f (j + 1)) * (((min j k : ℕ) : ℝ) + 1) * (g k - g (k + 1)) = ∑ i ∈ Finset.range n, f i * g i := by
  have h1 : ∀ j ∈ Finset.range n, ∀ k ∈ Finset.range n,
      (f j - f (j + 1)) * (((min j k : ℕ) : ℝ) + 1) * (g k - g (k + 1)) =
        ∑ i ∈ Finset.range n, (if i ≤ j then f j - f (j + 1) else 0) * (if i ≤ k then g k - g (k + 1) else 0) := by
    intro j hj k hk
    rw [lie_102 (Finset.mem_range.1 hj) (Finset.mem_range.1 hk), Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    split_ifs <;> ring
  calc _ = ∑ j ∈ Finset.range n, ∑ k ∈ Finset.range n, ∑ i ∈ Finset.range n,
        (if i ≤ j then f j - f (j + 1) else 0) * (if i ≤ k then g k - g (k + 1) else 0) :=
        Finset.sum_congr rfl fun j hj => Finset.sum_congr rfl fun k hk => h1 j hj k hk
    _ = ∑ j ∈ Finset.range n, ∑ i ∈ Finset.range n, ∑ k ∈ Finset.range n,
        (if i ≤ j then f j - f (j + 1) else 0) * (if i ≤ k then g k - g (k + 1) else 0) :=
        Finset.sum_congr rfl fun j _ => Finset.sum_comm
    _ = ∑ i ∈ Finset.range n, ∑ j ∈ Finset.range n, ∑ k ∈ Finset.range n,
        (if i ≤ j then f j - f (j + 1) else 0) * (if i ≤ k then g k - g (k + 1) else 0) := Finset.sum_comm
    _ = ∑ i ∈ Finset.range n, (∑ j ∈ Finset.range n, if i ≤ j then f j - f (j + 1) else 0) *
        (∑ k ∈ Finset.range n, if i ≤ k then g k - g (k + 1) else 0) :=
        Finset.sum_congr rfl fun i _ => (Finset.sum_mul_sum _ _ _ _).symm
    _ = ∑ i ∈ Finset.range n, f i * g i := by
        refine Finset.sum_congr rfl fun i hi => ?_
        have hi' := (Finset.mem_range.1 hi).le
        rw [exists_derivative_valuation_step f i n hi', exists_derivative_valuation_step g i n hi', pairing_neg_left, hgn, sub_zero, sub_zero]

theorem sum_by_parts_range (n : ℕ) (f g : ℕ → ℝ) (pairing_neg_left : f n = 0) (hgn : g n = 0) :
    ∑ j : Fin n, ∑ k : Fin n, (f j - f (j + 1)) * (((min (j : ℕ) (k : ℕ) : ℕ) : ℝ) + 1) * (g k - g (k + 1)) =
      ∑ i ∈ Finset.range n, f i * g i := by
  rw [← abel n f g pairing_neg_left hgn, ← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun j _ => ?_
  exact Fin.sum_univ_eq_sum_range (fun k => (f j - f (j + 1)) * (((min (j : ℕ) k : ℕ) : ℝ) + 1) * (g k - g (k + 1))) n

end ExtendedRiemannHypothesis_1.PrimeMeasureTheory.PrimeMeasureBounds_3

namespace ExtendedRiemannHypothesis_1.PrimeMeasureTheory
open Ari_102 Ari_102.PrimeLocalAnalysis Ari_102.Pri_101 MetricCone Matrix ExtendedRiemannHypothesis_1.PrimeReduction_3

variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : prime_measure_space_2 p} [W.IsDense] {D : CommonMeasureFamily W} (S : DerivationEmbeddingInvariance D)
  {U : Set ℝ} {lam : ℝ≥0} {m r : ℕ} {ξ : local_measure_index W (m + 1)} {Z : Fin (r + 1) → characteristic_locus → ZMod (p ^ (m + 1))}
  {c : Fin (r + 1) → ℕ → ℝ≥0}

theorem PrimeMeasureBounds_3.lifted_basis_scalar_step (r : ℕ) (x : witt_vector_ring p) : IntegralDifferentialBasis (scalar_step_matrix r x) :=
  ExtendedRiemannHypothesis_1.PrimeReduction_3.ExactFibreBounds.Fra_100.residue_ring_matrix_bound.lifted_basis_of_is_unit_det (by rw [det_elementary_matrix_1]; exact isUnit_one)

theorem witt_coordinate_congr (hU : IsOpen U) (hUI : U ⊆ ima_100 p) (ok : AffineRelationSystem p (recursive_weight_bound U) lam) (hξ : local_index_and_sum_pullback S U lam m ξ)
    (hc : coefficient_level_condition (m + 1) c) (hic : prime_sign_condition p (eq_zero_of_forall_lie_eq_zero c U)) (int_109 : siegel_uniformization_1 fun ω α => Z α ω) {x x' : witt_vector_ring p}
    (hx : x.coeff 0 = x'.coeff 0) :
    ξ Z (scalar_step_matrix r x) (exi_102 (m + 1) c) = ξ Z (scalar_step_matrix r x') (exi_102 (m + 1) c) :=
  LocalMeasureChoice.witt_coordinate_congr S hU hUI ok hξ hc hic int_109 hx

theorem affine_relation_level_estimate (hU : IsOpen U) (hUI : U ⊆ ima_100 p) (ok : AffineRelationSystem p (recursive_weight_bound U) lam) (hξ : local_index_and_sum_pullback S U lam m ξ)
    (hc : coefficient_level_condition (m + 1) c) (hfc : denominator_growth_condition p (eq_zero_of_forall_lie_eq_zero c U)) {y : Fin (r + 1) → ℕ → ℝ≥0} (hy : coefficient_level_condition (m + 1) y) (hfy : denominator_growth_condition p (eq_zero_of_forall_lie_eq_zero y U))
    (int_109 : siegel_uniformization_1 fun ω α => Z α ω) {x : witt_vector_ring p} {v : ℤ} (hxv : IsUnit (x - (v : witt_vector_ring p))) :
    matrix_family_bilinear_form (theta_signed_value S (m + 1) (eq_zero_of_forall_lie_eq_zero y U) (fun ω α => Z α ω) v) (ξ Z (scalar_step_matrix r x) (exi_102 (m + 1) c)) =
      sign_order_pairing p (m + 1) (eq_zero_of_forall_lie_eq_zero y U) (eq_zero_of_forall_lie_eq_zero c U) :=
  PrimeDensityBound.affine_relation_level_estimate S hU hUI ok hξ hc hfc hy hfy int_109 hxv

theorem witt_coordinate_uniformization (hU : IsOpen U) (hUI : U ⊆ ima_100 p) (ok : AffineRelationSystem p (recursive_weight_bound U) lam) (hξ : local_index_and_sum_pullback S U lam m ξ)
    (hc : coefficient_level_condition (m + 1) c) {c' : Fin (r + 1) → ℕ → ℝ≥0} (hc' : coefficient_level_condition (m + 1) c') (int_109 : siegel_uniformization_1 fun ω α => Z α ω)
    (x : witt_vector_ring p) :
    matrix_family_bilinear_form (ξ Z (scalar_step_matrix r x) (exi_102 (m + 1) c)) (ξ Z (scalar_step_matrix r x) (exi_102 (m + 1) c')) =
      sign_order_distance p (m + 1) (eq_zero_of_forall_lie_eq_zero c U) (eq_zero_of_forall_lie_eq_zero c' U) := by
  rw [hξ.2.gram Z (scalar_step_matrix r x) _ _ int_109 (PrimeMeasureBounds_3.lifted_basis_scalar_step r x), Fintype.sum_prod_type]
  unfold sign_order_distance
  refine Finset.sum_congr rfl fun α _ => ?_
  simp only [Fintype.sum_prod_type]
  have h1 : ∀ j : Fin (m + 1), ∑ β : Fin (r + 1), ∑ k : Fin (m + 1), (exi_102 (m + 1) c (α, j) : ℝ) *
      number_field_zeta_condition.sum_100 (Fin (r + 1)) (m + 1) (pri_101 p (recursive_weight_bound U) (recursive_weight_bound U)) (α, j) (β, k) * (exi_102 (m + 1) c' (β, k) : ℝ) =
      ∑ k : Fin (m + 1), (exi_102 (m + 1) c (α, j) : ℝ) *
        ((((min (j : ℕ) (k : ℕ) : ℕ) : ℝ) + 1) * pri_101 p (recursive_weight_bound U) (recursive_weight_bound U)) * (exi_102 (m + 1) c' (α, k) : ℝ) := by
    intro j
    rw [Finset.sum_eq_single α]
    · refine Finset.sum_congr rfl fun k _ => ?_
      rw [number_field_zeta_condition.sum_100, if_pos rfl]
    · intro β _ hβ
      refine Finset.sum_eq_zero fun k _ => ?_
      rw [number_field_zeta_condition.sum_100, if_neg (Ne.symm hβ)]
      ring
    · intro h
      exact absurd (Finset.mem_univ α) h
  rw [Finset.sum_congr rfl fun j _ => h1 j]
  have hF : ∀ (d : Fin (r + 1) → ℕ → ℝ≥0), coefficient_level_condition (m + 1) d → ∀ j : ℕ,
      ((d α j - d α (j + 1) : ℝ≥0) : ℝ) = (d α j : ℝ) - d α (j + 1) :=
    fun d hd j => NNReal.coe_sub (hd.1 α (Nat.le_succ j))
  have e1 : ∀ j k : Fin (m + 1), (exi_102 (m + 1) c (α, j) : ℝ) *
      ((((min (j : ℕ) (k : ℕ) : ℕ) : ℝ) + 1) * pri_101 p (recursive_weight_bound U) (recursive_weight_bound U)) * (exi_102 (m + 1) c' (α, k) : ℝ) =
      ((c α j : ℝ) - c α (j + 1)) * (((min (j : ℕ) (k : ℕ) : ℕ) : ℝ) + 1) * ((c' α k : ℝ) - c' α (k + 1)) *
        pri_101 p (recursive_weight_bound U) (recursive_weight_bound U) := by
    intro j k
    simp only [exi_102]
    rw [hF c hc, hF c' hc']
    ring
  rw [Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => e1 j k]
  simp only [← Finset.sum_mul]
  rw [PrimeMeasureBounds_3.sum_by_parts_range (m + 1) (fun i => (c α i : ℝ)) (fun i => (c' α i : ℝ))
    (by simp [hc.2 α (m + 1) le_rfl]) (by simp [hc'.2 α (m + 1) le_rfl])]
  simp only [com_125.Cone.sum_100, eq_zero_of_forall_lie_eq_zero, com_125.Cone.PrimeMeasure_13.local_profile_smul, com_125.Cone.PrimeMeasure_13.local_measure_tendsto_zero hUI,
    com_125.Cone.PrimeMeasure_13.smul_prime_profile_pairing]
  rw [Finset.sum_mul]

theorem assignment_swap_coordinates (hU : IsOpen U) (hUI : U ⊆ ima_100 p) (ok : AffineRelationSystem p (recursive_weight_bound U) lam) (hξ : local_index_and_sum_pullback S U lam m ξ)
    (hc : coefficient_level_condition (m + 1) c) (x : witt_vector_ring p) :
    EquivariantFiltrationAssignment fun E : characteristic_locus → Fin (r + 1) → ZMod (p ^ (m + 1)) => ξ (fun α ω => E ω α) (scalar_step_matrix r x) (exi_102 (m + 1) c) :=
  (PrimeBlockWeights.residue_assignment_transpose S hU hUI ok hξ hc x).1

theorem bilinear_form_nonneg_2 (hU : IsOpen U) (hUI : U ⊆ ima_100 p) (ok : AffineRelationSystem p (recursive_weight_bound U) lam) (hξ : local_index_and_sum_pullback S U lam m ξ)
    (hc : coefficient_level_condition (m + 1) c) (int_109 : siegel_uniformization_1 fun ω α => Z α ω) (x : witt_vector_ring p) {u : W.M.F} (hu : admissible_parameter u) :
    0 ≤ matrix_family_bilinear_form (ξ Z (scalar_step_matrix r x) (exi_102 (m + 1) c)) u := by
  have h := PrimeBlockWeights.residue_assignment_transpose S hU hUI ok hξ hc x
  exact bilinear_form_nonneg_of_equivariant h.1 h.2 int_109 hu

theorem scalar_step_bounded_parameter (hU : IsOpen U) (hUI : U ⊆ ima_100 p) (ok : AffineRelationSystem p (recursive_weight_bound U) lam) (hξ : local_index_and_sum_pullback S U lam m ξ)
    (hc : coefficient_level_condition (m + 1) c) (int_109 : siegel_uniformization_1 fun ω α => Z α ω) (x : witt_vector_ring p) :
    bou_100 (fun ω α => Z α ω) (ξ Z (scalar_step_matrix r x) (exi_102 (m + 1) c)) := by
  intro g hg
  rw [hξ.2.modular_action_equivariance Z (scalar_step_matrix r x) _ g int_109 (PrimeMeasureBounds_3.lifted_basis_scalar_step r x)]
  have e : (fun α => prime_power_lift_condition_reindex g (Z α)) = Z := by
    funext α ω
    exact congrArg (fun F => F ω α) hg
  rw [e]

theorem neg_sign_weight_bound (hU : IsOpen U) (hUI : U ⊆ ima_100 p) (ok : AffineRelationSystem p (recursive_weight_bound U) lam) (hξ : local_index_and_sum_pullback S U lam m ξ)
    (hc : coefficient_level_condition (m + 1) c) (int_109 : siegel_uniformization_1 fun ω α => Z α ω) (x : witt_vector_ring p) (B : FilteredNilpotentGenerators) :
    -sign_weight p (m + 1) (eq_zero_of_forall_lie_eq_zero c U) ≤ matrix_family_bilinear_form (ξ Z (scalar_step_matrix r x) (exi_102 (m + 1) c)) (B.exi_106 W) :=
  PrimeDistribution.neg_sign_weight_bound S hU hUI ok hξ hc int_109 x B

end ExtendedRiemannHypothesis_1.PrimeMeasureTheory
