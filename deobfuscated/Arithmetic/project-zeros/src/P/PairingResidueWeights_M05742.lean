module
public import P.MatrixFactorZero_M50049
public import P.HomogeneousFormBound_M62594
public import P.UnitriangularReductionStep_M10922
import P.ExistsBaseCoordinatesOfGaloisStableLin_M82133
import P.SumCharacterMap_M52599
import P.PrimePowerLiftConditionReindex_M74183
import P.DisjointAverageNormDistBounds_M28661
import P.EventuallyNormSubFderivLeSecondVariabl_M36795
import Mathlib.LinearAlgebra.Matrix.Transvection
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Data.ZMod.Basic

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ExtendedRiemannHypothesis_1.PrimeMeasureTheory
open Ari_102 Ari_102.PrimeLocalAnalysis Ari_102.Pri_101 MetricCone Matrix witt_coefficient_submodule_membership PrimePowerMeasure

variable {p : ℕ} [Fact p.Prime] {W : prime_measure_space_2 p} [W.IsDense] {D : CommonMeasureFamily W} (S : DerivationEmbeddingInvariance D) {n r : ℕ}

theorem triangular_unit_coordinate_relation {a : SignOrderData r} (ha : sign_order_condition_1 n a) (period_pairing_add_left_1 : denominator_growth_condition p a)
    {T : Matrix (Fin (r + 1)) (Fin (r + 1)) (ZMod (p ^ n))} (hT : T.BlockTriangular OrderDual.toDual)
    (h_loc_23 : ∀ i, IsUnit (T i i)) {F : characteristic_locus → Fin (r + 1) → ZMod (p ^ n)} (hF : siegel_uniformization_1 F) :
    com_125.Cone.homogeneous_mem_span_of_degree_gt S n a (fun ω => T *ᵥ F ω) = com_125.Cone.homogeneous_mem_span_of_degree_gt S n a F := by
  have key : ∀ d : ℕ, com_125.Cone.homogeneous_mem_span_of_degree_gt S n a (fun ω => matrix_step T (r + 1 - d) *ᵥ F ω) =
      com_125.Cone.homogeneous_mem_span_of_degree_gt S n a F := by
    intro d
    induction d with
    | zero =>
      congr 1
      funext ω
      ext i
      rw [partial_matrix_mul_vec_apply, if_neg (by have := i.isLt; omega)]
    | succ d ih =>
      by_cases hd : r + 1 ≤ d
      · rwa [show r + 1 - (d + 1) = r + 1 - d by omega]
      set m : Fin (r + 1) := ⟨r - d, by omega⟩ with hm
      have h_cont_63 : (m : ℕ) = r - d := rfl
      have hY : siegel_uniformization_1 fun ω => matrix_step T (r + 1 - d) *ᵥ F ω := uniformization_mul_vec hF (is_unit_det_triangular_minor hT h_loc_23 _)
      set Y : characteristic_locus → Fin (r + 1) → ZMod (p ^ n) := fun ω => matrix_step T (r + 1 - d) *ᵥ F ω with h_loc_21456
      have h_le_5129 : ∀ ω j, Y ω j = if r + 1 - d ≤ (j : ℕ) then (T *ᵥ F ω) j else F ω j :=
        fun ω j => partial_matrix_mul_vec_apply T _ (F ω) j
      set c : Fin (r + 1) → ZMod (p ^ n) := fun j => if (j : ℕ) < m then T m j else 0 with hc
      have commute_adjoin_of_commute_pow : c m = 0 := show (if (m : ℕ) < m then T m m else 0) = 0 from if_neg (lt_irrefl _)
      have h_exists_120 : ∀ γ, c γ ≠ 0 → ∀ k, ∀ μ ∈ ima_100 p, a m k μ ≤ a γ k μ := by
        intro γ hγ k μ hμ
        have h_le_3720 : (γ : ℕ) < m := by
          by_contra h
          exact hγ (show (if (γ : ℕ) < m then T m γ else 0) = 0 from if_neg h)
        exact profile_antitone_on_interval period_pairing_add_left_1 (Fin.le_def.2 h_le_3720.le) k μ hμ
      have step := sign_order_row_operation S ha m (h_loc_23 m).unit c commute_adjoin_of_commute_pow h_exists_120 Finset.univ Y hY
      rw [← ih, ← step]
      congr 1
      funext ω
      ext i
      by_cases hi : i = m
      · rw [hi, Function.update_self, partial_matrix_mul_vec_apply, if_pos (by omega), IsUnit.unit_spec,
          h_le_5129 ω m, if_neg (by omega)]
        simp only [Matrix.mulVec, dotProduct]
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ m), ← Finset.add_sum_erase _ _ (Finset.mem_univ m),
          commute_adjoin_of_commute_pow, zero_mul, zero_add]
        congr 1
        refine Finset.sum_congr rfl fun j hj => ?_
        have h_ne_41 : (j : ℕ) ≠ m := fun h => Finset.ne_of_mem_erase hj (Fin.ext h)
        rw [h_le_5129 ω j]
        simp only [hc]
        rcases Nat.lt_or_gt_of_ne h_ne_41 with h | h
        · rw [if_pos h, if_neg (by omega)]
        · rw [if_neg (by omega), zero_mul, hT (OrderDual.toDual_lt_toDual.2 (Fin.lt_def.2 h)), zero_mul]
      · have hiv : (i : ℕ) ≠ m := fun h => hi (Fin.ext h)
        rw [Function.update_of_ne hi, partial_matrix_mul_vec_apply, h_le_5129]
        split_ifs <;> first | rfl | omega
  have h0 : matrix_step T (r + 1 - (r + 1)) = T := by
    ext i j
    simp [matrix_step]
  simpa only [h0] using key (r + 1)

theorem triangular_unit_transform {a : SignOrderData r} (ha : sign_order_condition_1 n a) (hra : sign_order_condition_2 p a)
    {T : Matrix (Fin (r + 1)) (Fin (r + 1)) (ZMod (p ^ n))} (hT : T.BlockTriangular id)
    (h_loc_23 : ∀ i, IsUnit (T i i)) {F : characteristic_locus → Fin (r + 1) → ZMod (p ^ n)} (hF : siegel_uniformization_1 F) :
    com_125.Cone.homogeneous_mem_span_of_degree_gt S n a (fun ω => T *ᵥ F ω) = com_125.Cone.homogeneous_mem_span_of_degree_gt S n a F := by
  have h_mem_1883 : siegel_uniformization_1 fun ω => T *ᵥ F ω := uniformization_mul_vec hF (is_unit_det_of_triangular hT h_loc_23)
  have hT' : (T.submatrix Fin.rev Fin.rev).BlockTriangular OrderDual.toDual := by
    intro i j hij
    have : Fin.rev j < Fin.rev i :=
      Fin.rev_lt_iff.2 (by rw [Fin.rev_rev]; exact OrderDual.toDual_lt_toDual.1 hij)
    exact hT this
  have h := triangular_unit_coordinate_relation S (a := a ∘ Fin.rev) (fun i => ha _) (denominator_growth_rev_1 hra) hT' (fun i => h_loc_23 _)
    (siegel_uniformization_rev hF)
  rw [cone_invariant_under_reversal S ha h_mem_1883, cone_invariant_under_reversal S ha hF, ← h]
  congr 1
  funext ω
  ext i
  simp only [Function.comp_apply, Matrix.mulVec, dotProduct, Matrix.submatrix_apply]
  exact (Equiv.sum_comp Fin.revPerm fun j => T (Fin.rev i) j * F ω j).symm

variable {Z : characteristic_locus → Fin (r + 1) → ZMod (p ^ n)}

private theorem exists_geometric_fiber_matrix {y a : SignOrderData r} (hy : sign_order_condition_1 n y) (ha : sign_order_condition_1 n a) (hfy : denominator_growth_condition p y)
    (period_pairing_add_left_1 : denominator_growth_condition p a) (int_109 : siegel_uniformization_1 Z) {u v : marked_geometric_fiber} (huv : marked_geometric_fiber.exists_multiple_of_eigenvalue_mem p u ≠ marked_geometric_fiber.exists_multiple_of_eigenvalue_mem p v) :
    ∃ C : Matrix (Fin (r + 1)) (Fin (r + 1)) (ZMod (p ^ n)), IsUnit C.det ∧
      optional_residue_weight S n y Z v = com_125.Cone.homogeneous_mem_span_of_degree_gt S n y (fun ω => C *ᵥ Z ω) ∧
      optional_residue_weight S n a Z u = com_125.Cone.homogeneous_mem_span_of_degree_gt S n (a ∘ Fin.rev) (fun ω => C *ᵥ Z ω) := by
  rcases v with _ | v <;> rcases u with _ | u
  · exact absurd rfl huv
  · obtain ⟨T₂, h1, polynomial_relation_iff, h_loc_24689⟩ := exists_upper_triangular_step_factor r (u : ZMod (p ^ n))
    have h_mem_1021 := uniformization_int_smul int_109 (u : ZMod (p ^ n))
    refine ⟨(scalar_step_matrix r (u : ZMod (p ^ n))).submatrix Fin.rev id,
      is_unit_det_rev_rows _ (by rw [det_elementary_matrix_1]; exact isUnit_one), ?_, ?_⟩
    · show com_125.Cone.homogeneous_mem_span_of_degree_gt S n (y ∘ Fin.rev) Z = _
      have e1 : com_125.Cone.homogeneous_mem_span_of_degree_gt S n (y ∘ Fin.rev) Z =
          com_125.Cone.homogeneous_mem_span_of_degree_gt S n (y ∘ Fin.rev) (fun ω => exists_unique_power_series_lift (u : ZMod (p ^ n)) (Z ω)) := by
        conv_lhs => rw [show Z = fun ω => T₂ *ᵥ exists_unique_power_series_lift (u : ZMod (p ^ n)) (Z ω) from
          funext fun ω => by simp only [exists_unique_power_series_lift, Matrix.mulVec_mulVec, ← h1, Matrix.one_mulVec]]
        exact triangular_unit_transform S (a := y ∘ Fin.rev) (fun i => hy _) (denominator_growth_rev hfy) polynomial_relation_iff h_loc_24689 h_mem_1021
      have h_loc_7969 : (y ∘ Fin.rev) ∘ Fin.rev = y := funext fun i => by simp
      rw [e1, cone_invariant_under_reversal S (a := y ∘ Fin.rev) (fun i => hy _) h_mem_1021, h_loc_7969]
      rfl
    · show com_125.Cone.homogeneous_mem_span_of_degree_gt S n a (fun ω => exists_unique_power_series_lift (u : ZMod (p ^ n)) (Z ω)) = _
      rw [cone_invariant_under_reversal S ha h_mem_1021]
      rfl
  · obtain ⟨T₂, h1, polynomial_relation_iff, h_loc_24689⟩ := exists_upper_triangular_step_factor r (v : ZMod (p ^ n))
    refine ⟨scalar_step_matrix r (v : ZMod (p ^ n)), by rw [det_elementary_matrix_1]; exact isUnit_one, rfl, ?_⟩
    show com_125.Cone.homogeneous_mem_span_of_degree_gt S n (a ∘ Fin.rev) Z = _
    conv_lhs => rw [show Z = fun ω => T₂ *ᵥ (scalar_step_matrix r (v : ZMod (p ^ n)) *ᵥ Z ω) from
      funext fun ω => by rw [Matrix.mulVec_mulVec, ← h1, Matrix.one_mulVec]]
    exact triangular_unit_transform S (a := a ∘ Fin.rev) (fun i => ha _) (denominator_growth_rev period_pairing_add_left_1) polynomial_relation_iff h_loc_24689 (uniformization_int_smul int_109 _)
  · have eva_108 : ((u : ℤ) : ZMod p) ≠ (v : ZMod p) := fun h => huv (by simp only [marked_geometric_fiber.exists_multiple_of_eigenvalue_mem, h])
    obtain ⟨C, T₁, T₂, hC, h1, h2, pol_110, h_arg_5274, polynomial_relation_iff, h_loc_24689⟩ :=
      exists_reversed_triangular_factors r (u : ZMod (p ^ n)) (v : ZMod (p ^ n)) (is_unit_sub_of_ne_mod_prime eva_108)
    have h_loc_21661 : siegel_uniformization_1 fun ω => C *ᵥ Z ω := uniformization_mul_vec int_109 hC
    refine ⟨C, hC, ?_, ?_⟩
    · show com_125.Cone.homogeneous_mem_span_of_degree_gt S n y (fun ω => exists_unique_power_series_lift (v : ZMod (p ^ n)) (Z ω)) = _
      simp only [exists_unique_power_series_lift, h1, ← Matrix.mulVec_mulVec]
      exact triangular_unit_coordinate_relation S hy hfy pol_110 h_arg_5274 h_loc_21661
    · show com_125.Cone.homogeneous_mem_span_of_degree_gt S n a (fun ω => exists_unique_power_series_lift (u : ZMod (p ^ n)) (Z ω)) = _
      rw [cone_invariant_under_reversal S ha (uniformization_int_smul int_109 _)]
      have e : (fun ω => exists_unique_power_series_lift (u : ZMod (p ^ n)) (Z ω) ∘ Fin.rev) = fun ω => T₂ *ᵥ (C *ᵥ Z ω) := by
        funext ω
        rw [Matrix.mulVec_mulVec, ← h2]
        rfl
      rw [e]
      exact triangular_unit_transform S (a := a ∘ Fin.rev) (fun i => ha _) (denominator_growth_rev period_pairing_add_left_1) polynomial_relation_iff h_loc_24689 h_loc_21661

theorem theta_signed_value_congr {a : SignOrderData r} (ha : sign_order_condition_1 n a) (hia : prime_sign_condition p a) (int_109 : siegel_uniformization_1 Z) {v v' : ℤ}
    (wed_100 : (v : ZMod p) = v') : theta_signed_value S n a Z v = theta_signed_value S n a Z v' := by
  obtain ⟨k, hk⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub v v' p).1 wed_100
  have hQ := scalar_step_induction r (fun M => M.BlockTriangular id ∧ (∀ j, M j j = 1) ∧
      ∀ G : characteristic_locus → Fin (r + 1) → ZMod (p ^ n), siegel_uniformization_1 G →
        com_125.Cone.homogeneous_mem_span_of_degree_gt S n a (fun ω => residue_matrix_transform M *ᵥ G ω) = com_125.Cone.homogeneous_mem_span_of_degree_gt S n a G)
    ⟨Matrix.blockTriangular_one, fun j => Matrix.one_apply_eq j,
      fun G _ => by simp only [matrix_dilation_one, Matrix.one_mulVec]⟩
    (fun M i y hM => unitriangular_reduction_step S ha hia M i y hM) (k : ZMod (p ^ n))
  have h := hQ.2.2 _ (uniformization_int_smul int_109 (v : ZMod (p ^ n)))
  rw [matrix_dilation_scalar_step] at h
  have hx : (p : ZMod (p ^ n)) * k + v = v' := by
    have : (v' : ℤ) = p * k + v := by linarith
    rw [this]
    push_cast
    ring
  unfold theta_signed_value
  rw [← h]
  congr 1
  funext ω
  simp only [exists_unique_power_series_lift, Matrix.mulVec_mulVec, matrix_family_mul, hx]

theorem residue_weight_eq_of_constant_order {a : SignOrderData r} (ha : sign_order_condition_1 n a) (hc : ∀ i, a i = a 0) (int_109 : siegel_uniformization_1 Z) (v : marked_geometric_fiber) :
    optional_residue_weight S n a Z v = com_125.Cone.homogeneous_mem_span_of_degree_gt S n a Z := by
  cases v with
  | none =>
    show com_125.Cone.homogeneous_mem_span_of_degree_gt S n (a ∘ Fin.rev) Z = _
    congr 1
    funext i
    simp only [Function.comp_apply]
    rw [hc (Fin.rev i), hc i]
  | some v =>
    show com_125.Cone.homogeneous_mem_span_of_degree_gt S n a (fun ω => scalar_step_matrix r (v : ZMod (p ^ n)) *ᵥ Z ω) = _
    exact triangular_unit_transform S ha (fun i j μ _ => by rw [hc i.castSucc, hc i.succ]) (step_matrix_unitriangular r _).1
      (fun i => by rw [(step_matrix_unitriangular r _).2 i]; exact isUnit_one) int_109

theorem residue_pairing_compare {y a : SignOrderData r} (hy : sign_order_condition_1 n y) (ha : sign_order_condition_1 n a) (hfy : denominator_growth_condition p y)
    (period_pairing_add_left_1 : denominator_growth_condition p a) (int_109 : siegel_uniformization_1 Z) {u v : marked_geometric_fiber} (huv : marked_geometric_fiber.exists_multiple_of_eigenvalue_mem p u ≠ marked_geometric_fiber.exists_multiple_of_eigenvalue_mem p v) :
    matrix_family_bilinear_form (optional_residue_weight S n y Z v) (optional_residue_weight S n a Z u) = sign_order_pairing p n y a := by
  obtain ⟨C, hC, h1, h2⟩ := exists_geometric_fiber_matrix S hy ha hfy period_pairing_add_left_1 int_109 huv
  rw [h1, h2]
  exact com_125.Cone.bilinear_form_eq_sum S (B := a ∘ Fin.rev) hy (fun i => ha _) (uniformization_mul_vec int_109 hC)

theorem exists_matrix_of_distinct_fibers {y a : SignOrderData r} (hy : sign_order_condition_1 n y) (ha : sign_order_condition_1 n a) (hfy : denominator_growth_condition p y)
    (period_pairing_add_left_1 : denominator_growth_condition p a) (int_109 : siegel_uniformization_1 Z) {u v : marked_geometric_fiber} (huv : marked_geometric_fiber.exists_multiple_of_eigenvalue_mem p u ≠ marked_geometric_fiber.exists_multiple_of_eigenvalue_mem p v) :
    ∃ C : Matrix (Fin (r + 1)) (Fin (r + 1)) (ZMod (p ^ n)), IsUnit C.det ∧
      optional_residue_weight S n y Z v ⊞₂ optional_residue_weight S n a Z u = com_125.Cone.homogeneous_mem_span_of_degree_gt S n (y + a ∘ Fin.rev) fun ω => C *ᵥ Z ω := by
  obtain ⟨C, hC, h1, h2⟩ := exists_geometric_fiber_matrix S hy ha hfy period_pairing_add_left_1 int_109 huv
  refine ⟨C, hC, ?_⟩
  rw [h1, h2]
  exact (com_125.Cone.weighted_construction_add S (B := a ∘ Fin.rev) hy (fun i => ha _) (uniformization_mul_vec int_109 hC)).symm

theorem signed_theta_eq_zero_shift {y : SignOrderData r} (hy : sign_order_condition_1 n y) (h_loc_23522 : sign_order_condition_2 p y) (int_109 : siegel_uniformization_1 Z) (s : ℤ) :
    theta_signed_value S n y Z s = theta_signed_value S n y Z 0 := by
  unfold theta_signed_value
  have h0 : (fun ω => exists_unique_power_series_lift ((0 : ℤ) : ZMod (p ^ n)) (Z ω)) = Z := by
    funext ω
    simp [exists_unique_power_series_lift, matrix_factor_zero]
  rw [h0]
  exact triangular_unit_transform S hy h_loc_23522 (step_matrix_unitriangular r _).1 (fun i => by rw [(step_matrix_unitriangular r _).2 i]; exact isUnit_one) int_109

theorem pairing_residue_weights {y a : SignOrderData r} (hy : sign_order_condition_1 n y) (ha : sign_order_condition_1 n a) (int_109 : siegel_uniformization_1 Z) (v : marked_geometric_fiber) :
    matrix_family_bilinear_form (optional_residue_weight S n y Z v) (optional_residue_weight S n a Z v) = sign_order_distance p n y a := by
  cases v with
  | none =>
    show matrix_family_bilinear_form (com_125.Cone.homogeneous_mem_span_of_degree_gt S n (y ∘ Fin.rev) Z) (com_125.Cone.homogeneous_mem_span_of_degree_gt S n (a ∘ Fin.rev) Z) = _
    rw [com_125.Cone.bilinear_form_eq_sum S (A := y ∘ Fin.rev) (B := a ∘ Fin.rev) (fun i => hy _) (fun i => ha _) int_109]
    exact Equiv.sum_comp Fin.revPerm fun i => com_125.Cone.sum_100 p n (y i) (a i)
  | some v => exact com_125.Cone.bilinear_form_eq_sum S hy ha (uniformization_int_smul int_109 _)

theorem optional_residue_weight_add_1 {a b : SignOrderData r} (ha : sign_order_condition_1 n a) (hb : sign_order_condition_1 n b) (int_109 : siegel_uniformization_1 Z) (v : marked_geometric_fiber) :
    optional_residue_weight S n (a + b) Z v = optional_residue_weight S n a Z v ⊞₂ optional_residue_weight S n b Z v := by
  cases v with
  | none => exact com_125.Cone.weighted_construction_add S (A := a ∘ Fin.rev) (B := b ∘ Fin.rev) (fun i => ha _) (fun i => hb _) int_109
  | some v => exact com_125.Cone.weighted_construction_add S ha hb (uniformization_int_smul int_109 _)

theorem optional_residue_weight_smul {a : SignOrderData r} (ha : sign_order_condition_1 n a) (t : ℝ≥0) (int_109 : siegel_uniformization_1 Z) (v : marked_geometric_fiber) :
    optional_residue_weight S n (t • a) Z v = t • optional_residue_weight S n a Z v := by
  cases v with
  | none => exact com_125.Cone.weighted_span_nnreal_smul S (A := a ∘ Fin.rev) (fun i => ha _) t int_109
  | some v => exact com_125.Cone.weighted_span_nnreal_smul S ha t (uniformization_int_smul int_109 _)

theorem bounded_optional_residue_weight {a : SignOrderData r} (ha : sign_order_condition_1 n a) (int_109 : siegel_uniformization_1 Z) (v : marked_geometric_fiber) : bou_100 Z (optional_residue_weight S n a Z v) := by
  cases v with
  | none => exact com_125.Cone.bounded_parameter_of_uniform S (A := a ∘ Fin.rev) (fun i => ha _) int_109
  | some v =>
    exact (com_125.Cone.bounded_parameter_of_uniform S ha (uniformization_int_smul int_109 (v : ZMod (p ^ n)))).mono
      (FiniteWeights_9.observable_relation_comp_1 (exists_unique_power_series_lift (v : ZMod (p ^ n))) Z)

theorem residue_weight_mem_polar_cone {a : SignOrderData r} (ha : sign_order_condition_1 n a) (int_109 : siegel_uniformization_1 Z) (v : marked_geometric_fiber) : mem_polar_cone_1 (optional_residue_weight S n a Z v) := by
  cases v with
  | none => exact (com_125.Cone.equivariant_of_nonnegative_bounds S (A := a ∘ Fin.rev) fun i => ha _).preserved_under_nonneg_shift Z int_109
  | some v => exact (com_125.Cone.equivariant_of_nonnegative_bounds S ha).preserved_under_nonneg_shift _ (uniformization_int_smul int_109 _)

theorem residue_pairing_nonneg {a : SignOrderData r} (ha : sign_order_condition_1 n a) (int_109 : siegel_uniformization_1 Z) (v : marked_geometric_fiber) {u : W.M.F} (hu : admissible_parameter u) :
    0 ≤ matrix_family_bilinear_form (optional_residue_weight S n a Z v) u := by
  cases v with
  | none => exact cone_bilinear_form_identity S (A := a ∘ Fin.rev) (fun i => ha _) int_109 hu
  | some v => exact cone_bilinear_form_identity S ha (uniformization_int_smul int_109 _) hu

theorem residue_pairing_base {a : SignOrderData r} (ha : sign_order_condition_1 n a) (int_109 : siegel_uniformization_1 Z) (v : marked_geometric_fiber) (B : FilteredNilpotentGenerators) :
    -sign_weight p n a ≤ matrix_family_bilinear_form (optional_residue_weight S n a Z v) (B.exi_106 W) := by
  cases v with
  | none =>
    have h := com_125.Cone.homogeneous_form_bound S (A := a ∘ Fin.rev) (fun i => ha _) int_109 B
    have hm : ∑ α, com_125.Cone.paired_integrals_eq_diagonal p n ((a ∘ Fin.rev) α) = sign_weight p n a :=
      Equiv.sum_comp Fin.revPerm fun i => com_125.Cone.paired_integrals_eq_diagonal p n (a i)
    rw [hm] at h
    exact h
  | some v => exact com_125.Cone.homogeneous_form_bound S ha (uniformization_int_smul int_109 _) B

theorem smul_theta_signed_value {a : SignOrderData r} (ha : sign_order_condition_1 n a) (int_109 : siegel_uniformization_1 Z) {g : residue_coordinate_space} {v : ℤ}
    (hg : prime_power_lift_condition_reindex g Z = fun ω => exists_unique_power_series_lift (v : ZMod (p ^ n)) (Z ω)) (s : ℤ) :
    g • theta_signed_value S n a Z s = theta_signed_value S n a Z (s + v) := by
  unfold theta_signed_value
  rw [(com_125.Cone.equivariant_of_nonnegative_bounds S ha).eqv g _ (uniformization_int_smul int_109 _)]
  congr 1
  funext ω
  show exists_unique_power_series_lift (s : ZMod (p ^ n)) (prime_power_lift_condition_reindex g Z ω) = _
  simp only [hg, exists_unique_power_series_lift, Matrix.mulVec_mulVec, matrix_family_mul, Int.cast_add]

end ExtendedRiemannHypothesis_1.PrimeMeasureTheory
