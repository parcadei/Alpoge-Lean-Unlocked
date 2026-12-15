module

public import P.ExistsMultipleOfEigenvalueMem_M18644
public import P.AffineRelationSystem_M23717
public import P.PairingResidueWeights_M05742
public import P.UnitriangularReductionStep_M10922
public import P.MatrixFactorZero_M50049
public import P.ExistsEventuallyZeroProfileMass_M12837
public import P.FinitePointModificationCongr_M12300

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace ExtendedRiemannHypothesis_1.PrimeMeasureTheory.PrimeMeasure
open Ari_102 Ari_102.PrimeLocalAnalysis Ari_102.Pri_101 MetricCone Had_100 weighted_atlas_transform

variable {p : ℕ} [Fact p.Prime] {W : prime_measure_space_2 p} [W.IsDense] {D : CommonMeasureFamily W} (S : DerivationEmbeddingInvariance D) {r n : ℕ}
  {Z : characteristic_locus → Fin (r + 1) → ZMod (p ^ n)}

open Classical in
def interval_field_element (U : Set ℝ) (Z : characteristic_locus → Fin (r + 1) → ZMod (p ^ n)) (v₁ v₂ : OnePoint (ZMod p))
    (ℓ : OnePoint (ZMod p) → marked_geometric_fiber) (v : OnePoint (ZMod p)) : W.M.F :=
  if v = v₁ ∨ v = v₂ then optional_residue_weight S n (sign_order_data r n (recursive_weight_bound U)) Z (ℓ v) else 0


omit [Fact p.Prime] [W.IsDense] in
private theorem denominator_growth_sign_order (γ : ℝ → ℝ≥0) : denominator_growth_condition p (sign_order_data r n γ) := by
  intro i j μ _
  simp only [sign_order_data, Pi.smul_apply]
  exact nsmul_le_nsmul_left zero_le (by simp; omega)

omit [Fact p.Prime] [W.IsDense] in
private theorem evaluation_span_denominator_growth (γ : ℝ → ℝ≥0) : denominator_growth_condition p (bounded_evaluation_span r n γ) := by
  intro _ j μ _
  simp [bounded_evaluation_span]

omit [Fact p.Prime] [W.IsDense] in
private theorem bounded_evaluation_span_condition (γ : ℝ → ℝ≥0) : sign_order_condition_2 p (bounded_evaluation_span r n γ) := by
  intro _ j μ _
  simp [bounded_evaluation_span]

private theorem family_bound_nsmul {a : ℕ → ℝ → ℝ≥0} (ha : com_125.nonnegative_function_family_bound n a) (k : ℕ) : com_125.nonnegative_function_family_bound n (k • a) := by
  obtain ⟨hm, ⟨B, hB⟩, hd, hz⟩ := ha
  refine ⟨fun m => ?_, ⟨k • B, fun m μ => ?_⟩, fun m μ => ?_, fun m hm' => ?_⟩
  · simpa [Pi.smul_apply] using (hm m).const_smul k
  · simp only [Pi.smul_apply]
    exact nsmul_le_nsmul_right (hB m μ) k
  · simp only [Pi.smul_apply]
    exact nsmul_le_nsmul_right (hd m μ) k
  · simp [hz m hm']

private theorem sign_order_of_open (hW : com_125.pri_102) {U : Set ℝ} (hUo : IsOpen U) (hUI : U ⊆ ima_100 p) :
    sign_order_condition_1 n (sign_order_data r n (recursive_weight_bound U)) := fun _ =>
  family_bound_nsmul (com_125.Cone.PrimeIntegrals_2.prime_projection_estimate hW hUo.measurableSet hUI le_rfl) _

private theorem evaluation_span_sign_order (hW : com_125.pri_102) {U : Set ℝ} (hUo : IsOpen U) (hUI : U ⊆ ima_100 p) :
    sign_order_condition_1 n (bounded_evaluation_span r n (recursive_weight_bound U)) := fun _ =>
  family_bound_nsmul (com_125.Cone.PrimeIntegrals_2.prime_projection_estimate hW hUo.measurableSet hUI le_rfl) _

private theorem sign_data_add_rev (γ : ℝ → ℝ≥0) : sign_order_data r n γ + sign_order_data r n γ ∘ Fin.rev = bounded_evaluation_span r n γ := by
  funext i
  simp only [Pi.add_apply, Function.comp_apply, sign_order_data, bounded_evaluation_span, Fin.val_rev, ← add_nsmul]
  congr 1
  have := i.isLt
  omega

private theorem rev_add_sign_data (γ : ℝ → ℝ≥0) : sign_order_data r n γ ∘ Fin.rev + sign_order_data r n γ = bounded_evaluation_span r n γ := by
  funext i
  simp only [Pi.add_apply, Function.comp_apply, sign_order_data, bounded_evaluation_span, Fin.val_rev, ← add_nsmul]
  congr 1
  have := i.isLt
  omega


omit [Fact p.Prime] [W.IsDense] in
private theorem power_series_lift_zero_eq_self (x : Fin (r + 1) → ZMod (p ^ n)) : exists_unique_power_series_lift ((0 : ℤ) : ZMod (p ^ n)) x = x := by
  simp [exists_unique_power_series_lift, matrix_factor_zero]

private theorem cone_span_transfer {a b : SignOrderData r} (ha : sign_order_condition_1 n a) (hb : sign_order_condition_1 n b)
    {F : characteristic_locus → Fin (r + 1) → ZMod (p ^ n)} (hF : siegel_uniformization_1 F) :
    com_125.Cone.homogeneous_mem_span_of_degree_gt S n (a + b) F = com_125.Cone.homogeneous_mem_span_of_degree_gt S n a F ⊞₂ com_125.Cone.homogeneous_mem_span_of_degree_gt S n b F := by
  have h := optional_residue_weight_add_1 S ha hb hF (some 0)
  simp only [optional_residue_weight, theta_signed_value, power_series_lift_zero_eq_self] at h
  exact h

private theorem homogeneous_span_add_1 (hW : com_125.pri_102) {U : Set ℝ} (hUo : IsOpen U) (hUI : U ⊆ ima_100 p)
    {F : characteristic_locus → Fin (r + 1) → ZMod (p ^ n)} (hF : siegel_uniformization_1 F) :
    com_125.Cone.homogeneous_mem_span_of_degree_gt S n (sign_order_data r n (recursive_weight_bound U)) F ⊞₂ com_125.Cone.homogeneous_mem_span_of_degree_gt S n (sign_order_data r n (recursive_weight_bound U) ∘ Fin.rev) F =
        com_125.Cone.homogeneous_mem_span_of_degree_gt S n (bounded_evaluation_span r n (recursive_weight_bound U)) F ∧
      com_125.Cone.homogeneous_mem_span_of_degree_gt S n (sign_order_data r n (recursive_weight_bound U) ∘ Fin.rev) F ⊞₂ com_125.Cone.homogeneous_mem_span_of_degree_gt S n (sign_order_data r n (recursive_weight_bound U)) F =
        com_125.Cone.homogeneous_mem_span_of_degree_gt S n (bounded_evaluation_span r n (recursive_weight_bound U)) F := by
  have hU := sign_order_of_open (n := n) (r := r) hW hUo hUI
  have h_loc_3192 : sign_order_condition_1 n (sign_order_data r n (recursive_weight_bound U) ∘ Fin.rev) := fun i => hU (Fin.rev i)
  constructor
  · rw [← cone_span_transfer S hU h_loc_3192 hF, sign_data_add_rev]
  · rw [← cone_span_transfer S h_loc_3192 hU hF, rev_add_sign_data]

open Matrix in
private theorem residue_weight_add_rev (hW : com_125.pri_102) (int_109 : siegel_uniformization_1 Z) {U : Set ℝ} (hUo : IsOpen U) (hUI : U ⊆ ima_100 p)
    {u v : marked_geometric_fiber} (huv : u.exists_multiple_of_eigenvalue_mem p ≠ v.exists_multiple_of_eigenvalue_mem p) :
    optional_residue_weight S n (sign_order_data r n (recursive_weight_bound U)) Z u ⊞₂ optional_residue_weight S n (sign_order_data r n (recursive_weight_bound U)) Z v = theta_signed_value S n (bounded_evaluation_span r n (recursive_weight_bound U)) Z 0 := by
  have hU := sign_order_of_open (n := n) (r := r) hW hUo hUI
  have h_loc_3192 : sign_order_condition_1 n (sign_order_data r n (recursive_weight_bound U) ∘ Fin.rev) := fun i => hU (Fin.rev i)
  have hV := evaluation_span_sign_order (n := n) (r := r) hW hUo hUI
  have hfU := denominator_growth_sign_order (p := p) (r := r) (n := n) (recursive_weight_bound U)
  have h_loc_5218 := witt_coefficient_submodule_membership.denominator_growth_rev hfU
  rcases u with _ | a <;> rcases v with _ | b
  · exact absurd rfl huv
  ·
    obtain ⟨T₂, h1, polynomial_relation_iff, h_loc_24689⟩ := exists_upper_triangular_step_factor r (b : ZMod (p ^ n))
    have hF := witt_coefficient_submodule_membership.uniformization_int_smul int_109 (b : ZMod (p ^ n))
    have eZ : Z = fun ω => T₂ *ᵥ exists_unique_power_series_lift (b : ZMod (p ^ n)) (Z ω) := by
      funext ω
      rw [exists_unique_power_series_lift, Matrix.mulVec_mulVec, ← h1, Matrix.one_mulVec]
    have hx : optional_residue_weight S n (sign_order_data r n (recursive_weight_bound U)) Z none =
        com_125.Cone.homogeneous_mem_span_of_degree_gt S n (sign_order_data r n (recursive_weight_bound U) ∘ Fin.rev) fun ω => exists_unique_power_series_lift (b : ZMod (p ^ n)) (Z ω) := by
      show com_125.Cone.homogeneous_mem_span_of_degree_gt S n (sign_order_data r n (recursive_weight_bound U) ∘ Fin.rev) Z = _
      conv_lhs => rw [eZ]
      exact triangular_unit_transform S h_loc_3192 h_loc_5218 polynomial_relation_iff h_loc_24689 hF
    rw [hx]
    show _ ⊞₂ com_125.Cone.homogeneous_mem_span_of_degree_gt S n (sign_order_data r n (recursive_weight_bound U)) (fun ω => exists_unique_power_series_lift (b : ZMod (p ^ n)) (Z ω)) = _
    rw [(homogeneous_span_add_1 S hW hUo hUI hF).2]
    exact signed_theta_eq_zero_shift S hV (bounded_evaluation_span_condition _) int_109 b
  ·
    obtain ⟨T₂, h1, polynomial_relation_iff, h_loc_24689⟩ := exists_upper_triangular_step_factor r (a : ZMod (p ^ n))
    have hF := witt_coefficient_submodule_membership.uniformization_int_smul int_109 (a : ZMod (p ^ n))
    have eZ : Z = fun ω => T₂ *ᵥ exists_unique_power_series_lift (a : ZMod (p ^ n)) (Z ω) := by
      funext ω
      rw [exists_unique_power_series_lift, Matrix.mulVec_mulVec, ← h1, Matrix.one_mulVec]
    have hx : optional_residue_weight S n (sign_order_data r n (recursive_weight_bound U)) Z none =
        com_125.Cone.homogeneous_mem_span_of_degree_gt S n (sign_order_data r n (recursive_weight_bound U) ∘ Fin.rev) fun ω => exists_unique_power_series_lift (a : ZMod (p ^ n)) (Z ω) := by
      show com_125.Cone.homogeneous_mem_span_of_degree_gt S n (sign_order_data r n (recursive_weight_bound U) ∘ Fin.rev) Z = _
      conv_lhs => rw [eZ]
      exact triangular_unit_transform S h_loc_3192 h_loc_5218 polynomial_relation_iff h_loc_24689 hF
    rw [hx]
    show com_125.Cone.homogeneous_mem_span_of_degree_gt S n (sign_order_data r n (recursive_weight_bound U)) (fun ω => exists_unique_power_series_lift (a : ZMod (p ^ n)) (Z ω)) ⊞₂ _ = _
    rw [(homogeneous_span_add_1 S hW hUo hUI hF).1]
    exact signed_theta_eq_zero_shift S hV (bounded_evaluation_span_condition _) int_109 a
  ·
    have hab : ((a : ℤ) : ZMod p) ≠ (b : ZMod p) := fun h => huv (by simp [marked_geometric_fiber.exists_multiple_of_eigenvalue_mem, h])
    obtain ⟨C, T₁, T₂, hC, h1, h2, pol_110, h_arg_5274, polynomial_relation_iff, h_loc_24689⟩ :=
      exists_reversed_triangular_factors r (a : ZMod (p ^ n)) (b : ZMod (p ^ n)) (PrimePowerMeasure.is_unit_sub_of_ne_mod_prime hab)
    have hF := witt_coefficient_submodule_membership.uniformization_mul_vec int_109 hC
    have antilinear_part_eq : (fun ω => exists_unique_power_series_lift (b : ZMod (p ^ n)) (Z ω)) = fun ω => T₁ *ᵥ (C *ᵥ Z ω) := by
      funext ω
      rw [exists_unique_power_series_lift, h1, Matrix.mulVec_mulVec]
    have complex_linear_part_basis : (fun ω => exists_unique_power_series_lift (a : ZMod (p ^ n)) (Z ω) ∘ Fin.rev) = fun ω => T₂ *ᵥ (C *ᵥ Z ω) := by
      funext ω
      rw [Matrix.mulVec_mulVec, ← h2]
      rfl
    have filtration_height_data : optional_residue_weight S n (sign_order_data r n (recursive_weight_bound U)) Z (some b) = com_125.Cone.homogeneous_mem_span_of_degree_gt S n (sign_order_data r n (recursive_weight_bound U)) fun ω => C *ᵥ Z ω := by
      show com_125.Cone.homogeneous_mem_span_of_degree_gt S n (sign_order_data r n (recursive_weight_bound U)) (fun ω => exists_unique_power_series_lift (b : ZMod (p ^ n)) (Z ω)) = _
      rw [antilinear_part_eq]
      exact triangular_unit_coordinate_relation S hU hfU pol_110 h_arg_5274 hF
    have xa : optional_residue_weight S n (sign_order_data r n (recursive_weight_bound U)) Z (some a) =
        com_125.Cone.homogeneous_mem_span_of_degree_gt S n (sign_order_data r n (recursive_weight_bound U) ∘ Fin.rev) fun ω => C *ᵥ Z ω := by
      show com_125.Cone.homogeneous_mem_span_of_degree_gt S n (sign_order_data r n (recursive_weight_bound U)) (fun ω => exists_unique_power_series_lift (a : ZMod (p ^ n)) (Z ω)) = _
      rw [witt_coefficient_submodule_membership.cone_invariant_under_reversal S hU (witt_coefficient_submodule_membership.uniformization_int_smul int_109 _), complex_linear_part_basis]
      exact triangular_unit_transform S h_loc_3192 h_loc_5218 polynomial_relation_iff h_loc_24689 hF
    rw [xa, filtration_height_data, (homogeneous_span_add_1 S hW hUo hUI hF).2, ← triangular_unit_coordinate_relation S hV (evaluation_span_denominator_growth _) pol_110 h_arg_5274 hF, ← antilinear_part_eq]
    exact signed_theta_eq_zero_shift S hV (bounded_evaluation_span_condition _) int_109 b

omit [W.IsDense] in
private theorem sum_two_point_support {M : Fin_101.{0} (padic_matrix_set_transform p)} {z : OnePoint (ZMod p) → M.F} {v₁ v₂ : OnePoint (ZMod p)}
    (h₁₂ : v₁ ≠ v₂) {N : Finset (OnePoint (ZMod p))} (h₁ : v₁ ∈ N) (h₂ : v₂ ∈ N)
    (h0 : ∀ v ∈ N, v ≠ v₁ → v ≠ v₂ → z v = 0) (s : OnePoint (ZMod p)) :
    real_place_factor p N z s = z v₁ ⊞₂ z v₂ := by
  classical
  unfold real_place_factor
  have hinj := (exists_intermediate_field_with_indep_generators (K := padic_matrix_set_transform p) p).injective
  have hg : ∀ v, z (Function.invFun (exists_intermediate_field_with_indep_generators (K := padic_matrix_set_transform p) p) (exists_intermediate_field_with_indep_generators p v)) = z v := fun v => by
    rw [Function.leftInverse_invFun hinj v]
  rw [finite_point_modification_stable (p := p) (z := fun w => z (Function.invFun (exists_intermediate_field_with_indep_generators (K := padic_matrix_set_transform p) p) w)) (s := exists_intermediate_field_with_indep_generators p s)
    (N := {exists_intermediate_field_with_indep_generators p v₁, exists_intermediate_field_with_indep_generators p v₂}) (N' := N.map (exists_intermediate_field_with_indep_generators p)) ?_ ?_]
  · rw [finite_modification_pair (p := p) (z := fun w => z (Function.invFun (exists_intermediate_field_with_indep_generators (K := padic_matrix_set_transform p) p) w)) (s := exists_intermediate_field_with_indep_generators p s)
      (hinj.ne h₁₂)]
    simp only [hg]
  · intro w hw
    simp only [Finset.mem_insert, Finset.mem_singleton] at hw
    rcases hw with rfl | rfl
    · exact Finset.mem_map_of_mem _ h₁
    · exact Finset.mem_map_of_mem _ h₂
  · intro w hw hwn
    obtain ⟨v, wed_100, rfl⟩ := Finset.mem_map.1 hw
    rw [hg]
    refine h0 v wed_100 (fun e => hwn ?_) (fun e => hwn ?_) <;> simp [e]

open Classical in
theorem affine_relation_two_points (hW : com_125.pri_102) (hn : 1 ≤ n) (int_109 : siegel_uniformization_1 Z) {U : Set ℝ} (hUo : IsOpen U)
    (hUI : U ⊆ ima_100 p) {lam : ℝ≥0} (h_arg_3063 : AffineRelationSystem p (recursive_weight_bound U) lam) {v₁ v₂ : OnePoint (ZMod p)} (h₁₂ : v₁ ≠ v₂) {K : Finset (OnePoint (ZMod p))}
    (h₁ : v₁ ∉ K) (h₂ : v₂ ∉ K) (ℓ : OnePoint (ZMod p) → marked_geometric_fiber) (hℓ : ∀ v, (ℓ v).exists_multiple_of_eigenvalue_mem p = v)
    (s : OnePoint (ZMod p)) :
    real_place_factor p (insert v₁ (insert v₂ K)) (interval_field_element S U Z v₁ v₂ ℓ) s = theta_signed_value S n (bounded_evaluation_span r n (recursive_weight_bound U)) Z 0 := by
  have eva_108 : ∀ v ∈ insert v₁ (insert v₂ K), v ≠ v₁ → v ≠ v₂ → interval_field_element S U Z v₁ v₂ ℓ v = 0 :=
    fun v _ e1 e2 => by simp [interval_field_element, e1, e2]
  rw [sum_two_point_support h₁₂ (Finset.mem_insert_self _ _) (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)) eva_108 s]
  have e1 : interval_field_element S U Z v₁ v₂ ℓ v₁ = optional_residue_weight S n (sign_order_data r n (recursive_weight_bound U)) Z (ℓ v₁) := by simp [interval_field_element]
  have e2 : interval_field_element S U Z v₁ v₂ ℓ v₂ = optional_residue_weight S n (sign_order_data r n (recursive_weight_bound U)) Z (ℓ v₂) := by simp [interval_field_element]
  rw [e1, e2]
  exact residue_weight_add_rev S hW int_109 hUo hUI (by rw [hℓ, hℓ]; exact h₁₂)

end ExtendedRiemannHypothesis_1.PrimeMeasureTheory.PrimeMeasure
