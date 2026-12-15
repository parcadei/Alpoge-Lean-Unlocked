import P.MemTransferZeroIffSmulEqZero_M10476
import P.LieNormBound_M15518
import P.MemHomogeneousSystem_M78420
import P.FieldRangeLeOfRatiosGenerate_M76016

set_option autoImplicit false
noncomputable section
namespace ArithmeticMatrix.C
open Matrix Complex
open finite_scale_index (IntegralLieBracket ad scaled_mul_mem_filtration block_mem_lie_algebra_iff arithmeticAction_1)
open finite_scale_index.L (SurjectiveParabolicLieEndomorphism transpose_ad_mul_eq_neg_mul_ad killing_det_ne_zero scaled_mul_mem_filtration_transpose ad_complexification complexify_mul_vec_1 complex_filtration_equals_real_image ad_smul_of_comm_ring ad_zero_2 exists_congruent_lift_of_small_coordinates lift_mul_inv_and_inv_mul mul_ad_eq_ad_mul)
variable {n : ℕ} {L : IntegralLieBracket n} {J₀ J : Fin n → ℝ}

def normalized_coordinate_ratio (J : Fin n → ℝ) : Fin n → ℂ := fun i => -I * J i
def zero_free_polydisc_iff_ring_bifiltration (μ : Fin n → ℂ) : Fin n → ℝ := fun i => -(μ i).im
theorem recover_normalized_coordinates_1 (J : Fin n → ℝ) : zero_free_polydisc_iff_ring_bifiltration (normalized_coordinate_ratio J) = J := funext fun i => by simp [zero_free_polydisc_iff_ring_bifiltration, normalized_coordinate_ratio]
theorem normalized_coordinate_ratio_injective : Function.Injective (normalized_coordinate_ratio (n := n)) := Function.LeftInverse.injective recover_normalized_coordinates_1
theorem chart_sup_of_prime_smul (J : Fin n → ℝ) : normalized_coordinate_ratio J = -I • block_mem_lie_algebra_iff J := rfl
theorem complexification_commutes_with_matrix_action (a : Matrix (Fin n) (Fin n) ℝ) (J : Fin n → ℝ) : a.map ofReal *ᵥ normalized_coordinate_ratio J = normalized_coordinate_ratio (a *ᵥ J) := by
  rw [chart_sup_of_prime_smul, chart_sup_of_prime_smul, complexify_mul_vec_1, mulVec_smul]
theorem valuation_predicate_eq_power_sum {R : Type} [Field R] [CharZero R] {k : ℕ} (hk : k ≠ 0) {x : Fin n → R} (h : x ∈ transfer_invariant_valuation_predicate L 0 R k) : x = 0 :=
  (smul_eq_zero.1 ((mem_transfer_zero_iff_smul_eq_zero L R k x).1 h)).resolve_left (Nat.cast_ne_zero.2 hk)

theorem period_points_eq_normalized_image : ArithmeticMatrix.homogeneous_system_of_integral_extension (approximation_of_integral L) = normalized_coordinate_ratio '' finite_scale_index.homogeneous_system_of_integral_extension L := by
  refine Set.Subset.antisymm ?_ (by rintro _ ⟨J, h, rfl⟩; exact neg_imaginary_smul_mem L J h)
  rintro _ ⟨J, v, s, p, wed_100, hs, rfl⟩
  obtain rfl := valuation_predicate_eq_power_sum one_ne_zero wed_100
  obtain rfl := valuation_predicate_eq_power_sum two_ne_zero hs
  have q := fun x => p.2.1 x ((mem_transfer_zero_iff_smul_eq_zero L ℝ 0 x).2 (by simp))
  refine ⟨J, ⟨Matrix.ext_of_mulVec_single fun i => ?_, PosDef.of_dotProduct_mulVec_pos (IsHermitian.neg ?_) fun x hx => ?_⟩, ?_⟩
  · rw [neg_mulVec]; exact (q _).1
  · show (scaled_mul_mem_filtration L ℝ * (1 + (2 : ℝ) • ad L ℝ J ^ 2))ᵀ = _
    rw [transpose_mul, scaled_mul_mem_filtration_transpose, transpose_add, transpose_one, transpose_smul, pow_two, transpose_mul, add_mul, mul_add,
      smul_mul_assoc, mul_assoc, transpose_ad_mul_eq_neg_mul_ad, mul_neg, ← mul_assoc, transpose_ad_mul_eq_neg_mul_ad, neg_mul, neg_neg, mul_assoc, one_mul, mul_one,
      mul_smul_comm]
  · rw [neg_mulVec, dotProduct_neg, star_trivial]
    refine neg_pos.2 ((q x).2 hx ?_)
    rw [show derivation_valuation_bound_mono ℝ (approximation_of_integral L).w = 0 from funext fun i => by simp [derivation_valuation_bound_mono, approximation_of_integral], mulVec_zero, dotProduct_zero]
  · funext i; simp [approximation_of_integral, ad, normalized_coordinate_ratio]

theorem map_mem_valuation_subring_iff (h : J₀ ∈ finite_scale_index.homogeneous_system_of_integral_extension L) : ArithmeticMatrix.prime_quotient_substitution_relations (approximation_of_integral L) (normalized_coordinate_ratio J₀) = normalized_coordinate_ratio '' finite_scale_index.prime_quotient_substitution_relations L J₀ := by
  have c1 : Continuous (normalized_coordinate_ratio (n := n)) := continuous_pi fun i => by unfold normalized_coordinate_ratio; fun_prop
  have c2 : Continuous (zero_free_polydisc_iff_ring_bifiltration (n := n)) := continuous_pi fun i => by unfold zero_free_polydisc_iff_ring_bifiltration; fun_prop
  unfold ArithmeticMatrix.prime_quotient_substitution_relations finite_scale_index.prime_quotient_substitution_relations
  rw [period_points_eq_normalized_image]
  refine Set.Subset.antisymm (fun μ m => ?_) ((isPreconnected_connectedComponentIn.image _ c1.continuousOn).subset_connectedComponentIn
    ⟨_, mem_connectedComponentIn h, rfl⟩ (Set.image_mono (connectedComponentIn_subset _ _)))
  obtain ⟨J, -, rfl⟩ := connectedComponentIn_subset _ _ m
  refine ⟨J, (isPreconnected_connectedComponentIn.image _ c2.continuousOn).subset_connectedComponentIn
    ⟨_, mem_connectedComponentIn (Set.mem_image_of_mem _ h), recover_normalized_coordinates_1 _⟩ ?_ ⟨_, m, recover_normalized_coordinates_1 _⟩, rfl⟩
  rintro _ ⟨μ, m, rfl⟩
  obtain ⟨J, j, rfl⟩ := connectedComponentIn_subset _ _ m
  rwa [recover_normalized_coordinates_1]

theorem period_mem_substitution_relations (h : J₀ ∈ finite_scale_index.homogeneous_system_of_integral_extension L) : normalized_coordinate_ratio J ∈ ArithmeticMatrix.prime_quotient_substitution_relations (approximation_of_integral L) (normalized_coordinate_ratio J₀) ↔ J ∈ finite_scale_index.prime_quotient_substitution_relations L J₀ := by
  rw [map_mem_valuation_subring_iff h, normalized_coordinate_ratio_injective.mem_set_image]

theorem substitution_relations_eq (h : J₀ ∈ finite_scale_index.homogeneous_system_of_integral_extension L) {a : Matrix (Fin n) (Fin n) ℝ} : ArithmeticMatrix.real_matrix_condition (approximation_of_integral L) (normalized_coordinate_ratio J₀) a ↔
    a.det ≠ 0 ∧ SurjectiveParabolicLieEndomorphism L a ∧ a.mulVec '' finite_scale_index.prime_quotient_substitution_relations L J₀ = finite_scale_index.prime_quotient_substitution_relations L J₀ := by
  unfold ArithmeticMatrix.real_matrix_condition
  rw [map_mem_valuation_subring_iff h, Set.image_image, ← normalized_coordinate_ratio_injective.image_injective.eq_iff (a := a.mulVec '' _), Set.image_image]
  simp only [complexification_commutes_with_matrix_action]
  exact ⟨fun e => ⟨e.1, e.2.1, e.2.2.2⟩, fun e => ⟨e.1, e.2.1, fun s hs => by rw [valuation_predicate_eq_power_sum two_ne_zero hs, mulVec_zero], e.2.2⟩⟩

theorem real_matrix_condition_iff (h : J₀ ∈ finite_scale_index.homogeneous_system_of_integral_extension L) {γ : GL (Fin n) ℤ} :
    ArithmeticMatrix.real_matrix_condition (approximation_of_integral L) (normalized_coordinate_ratio J₀) (γ.1.map (Int.cast : ℤ → ℝ)) ↔ finite_scale_index.real_matrix_condition L J₀ γ := by
  rw [substitution_relations_eq h]
  refine ⟨fun e => ⟨fun x => ?_, e.2.2⟩, fun e => ⟨(isUnit_det_of_right_inverse (lift_mul_inv_and_inv_mul (R := ℝ) γ).1).ne_zero, mul_ad_eq_ad_mul e, e.2⟩⟩
  have a : ∀ x : Fin n → ℤ, ad L ℝ (fun i => x i) = (ad L ℤ x).map (Int.castRingHom ℝ) := fun x => by
    ext p q
    simp only [ad, Matrix.sum_apply, Matrix.smul_apply, map_apply, smul_eq_mul, map_sum, map_mul, eq_intCast, Int.cast_id]
  have b := e.2.1 fun i => x i
  rw [show γ.1.map (Int.cast : ℤ → ℝ) *ᵥ (fun i => (x i : ℝ)) = fun i => ((γ.1 *ᵥ x) i : ℝ) from
    funext fun i => by simp [mulVec, dotProduct], a, a] at b
  refine Matrix.map_injective (f := Int.castRingHom ℝ) Int.cast_injective ?_
  simp only [Matrix.map_mul]
  exact b

theorem exists_map_of_embedding_families {a a' : Matrix (Fin n) (Fin n) ℝ} (m : SurjectiveParabolicLieEndomorphism L a) (e : a * a' = 1) (h : J ∈ finite_scale_index.prime_quotient_substitution_relations L J₀) (h' : a *ᵥ J ∈ finite_scale_index.prime_quotient_substitution_relations L J₀) :
    a.mulVec '' finite_scale_index.prime_quotient_substitution_relations L J₀ ⊆ finite_scale_index.prime_quotient_substitution_relations L J₀ := by
  refine subset_of_subset_of_eq ((isPreconnected_connectedComponentIn.image _
    a.mulVecLin.continuous_of_finiteDimensional.continuousOn).subset_connectedComponentIn ⟨_, h, rfl⟩ ?_)
    (connectedComponentIn_eq h').symm
  rintro _ ⟨y, p, rfl⟩
  exact m.homogeneous_system_of_integral_extension e (connectedComponentIn_subset _ _ p)

theorem trans (h : J₀ ∈ finite_scale_index.homogeneous_system_of_integral_extension L) (j : J ∈ finite_scale_index.prime_quotient_substitution_relations L J₀) : ∃ a, ArithmeticMatrix.real_matrix_condition (approximation_of_integral L) (normalized_coordinate_ratio J₀) a ∧ a *ᵥ J = J₀ := by
  obtain ⟨Y, -, ⟨u, m⟩, e⟩ := (finite_scale_index.L.lie_norm_bound _ L _ h).2.2.2.2.2.1 J j
  generalize NormedSpace.exp (ad L ℝ Y) = a at u m e
  have u' := (isUnit_iff_isUnit_det _).1 u
  have e1 := mul_nonsing_inv a u'
  have e2 := nonsing_inv_mul a u'
  have e' : a⁻¹ *ᵥ J = J₀ := by rw [e, mulVec_mulVec, e2, one_mulVec]
  have eventually_eq_of_equal_invariants : J₀ ∈ finite_scale_index.prime_quotient_substitution_relations L J₀ := mem_connectedComponentIn h
  refine ⟨a⁻¹, (substitution_relations_eq h).2 ⟨(isUnit_det_of_right_inverse e2).ne_zero, SurjectiveParabolicLieEndomorphism.exi_104 m e1,
    (exists_map_of_embedding_families (SurjectiveParabolicLieEndomorphism.exi_104 m e1) e2 j (e' ▸ eventually_eq_of_equal_invariants)).antisymm fun y p => ⟨a *ᵥ y, exists_map_of_embedding_families m e1 eventually_eq_of_equal_invariants (e ▸ j) ⟨y, p, rfl⟩, ?_⟩⟩, e'⟩
  rw [mulVec_mulVec, e2, one_mulVec]

variable (L J₀) in
def absolute_value_profile_condition {d : ℕ} (J : Fin n → ℝ) (B : Fin n → Fin d → ℂ) : Prop :=
  J ∈ finite_scale_index.prime_quotient_substitution_relations L J₀ ∧ (ad L ℝ J).map ofReal * of B = I • of B ∧ (of B).rank = d

theorem frames (h : J₀ ∈ finite_scale_index.homogeneous_system_of_integral_extension L) {d : ℕ} (hd : d = finite_scale_index.mollify_support_and_fderiv L J₀) (j : J ∈ finite_scale_index.prime_quotient_substitution_relations L J₀) : ∃ B : Fin n → Fin d → ℂ, absolute_value_profile_condition L J₀ J B ∧
    ∀ F : Fin n → Fin d → ℂ, absolute_value_profile_condition L J₀ J F → ((of F)ᴴ * scaled_mul_mem_filtration L ℂ * of F).det ≠ 0 ∧
      ∃ u : Matrix (Fin d) (Fin d) ℂ, u.det ≠ 0 ∧ of F = of B * u := by
  subst hd
  obtain ⟨B₀, T, d, c, -, -, -, f⟩ := finite_scale_index.RationalBoxApproximation.canonical_height_criterion finite_scale_index.L.lie_norm_bound finite_scale_index.L.lie_matrix_norm_bound ⟨n, L, J₀, h⟩
  obtain ⟨f1, -, -, -, -, f2⟩ := f J j
  exact ⟨_, f1, fun F p => ⟨Sym_100.ContinuousMatrices_1.sum_100 p, (f2 F p).2.imp fun u q => ⟨q.1, q.2.1⟩⟩⟩

theorem ad_normalized_coordinate (J : Fin n → ℝ) : ad L ℂ (normalized_coordinate_ratio J) = -I • (ad L ℝ J).map ofReal := by rw [chart_sup_of_prime_smul, ad_smul_of_comm_ring, ad_complexification]

theorem isolate_weight_component {d : Type} (A : Matrix (Fin n) (Fin n) ℂ) (F : Matrix (Fin n) d ℂ) : (-I • A) * F = F ↔ A * F = I • F := by
  rw [Matrix.smul_mul]
  refine ⟨fun e => ?_, fun e => by rw [e, smul_smul]; simp⟩
  conv_rhs => rw [← e, smul_smul]
  simp

theorem adjoint_intertwining_criterion (h : J₀ ∈ finite_scale_index.homogeneous_system_of_integral_extension L) : ArithmeticMatrix.mollify_support_and_fderiv (approximation_of_integral L) (normalized_coordinate_ratio J₀) = finite_scale_index.mollify_support_and_fderiv L J₀ := by
  have k := (killing_det_ne_zero (R := ℂ) h).isUnit
  obtain ⟨B, b, -⟩ := frames h rfl (mem_connectedComponentIn h)
  have e : (ad L ℂ (normalized_coordinate_ratio J₀) + 1).rank = (1 - ad L ℂ (normalized_coordinate_ratio J₀)).rank := by
    rw [← rank_transpose, ← rank_mul_eq_left_of_isUnit_det _ _ k, ← rank_mul_eq_right_of_isUnit_det _ (1 - _) k,
      transpose_add, transpose_one, add_mul, transpose_ad_mul_eq_neg_mul_ad, mul_sub, mul_one, one_mul, neg_add_eq_sub]
  have r := (1 - ad L ℂ (normalized_coordinate_ratio J₀)).mulVecLin.finrank_range_add_finrank_ker
  have s : (1 - ad L ℂ (normalized_coordinate_ratio J₀)).mulVecLin.ker = (of B).mulVecLin.range := by
    refine le_antisymm (fun x hx => ?_) ?_
    · have hx' : ad L ℂ (normalized_coordinate_ratio J₀) * replicateCol Unit x = replicateCol Unit x := by
        rw [← replicateCol_mulVec]
        rw [LinearMap.mem_ker, mulVecLin_apply, sub_mulVec, one_mulVec, sub_eq_zero] at hx
        rw [← hx]
      rw [ad_normalized_coordinate, isolate_weight_component] at hx'
      have := Sym_100.ContinuousMatrices_1.frame_matrix_mul (D := Sym_100.ContinuousMatrices_1.com_124 (ad L ℝ J₀)) hx'
      rw [Sym_100.ContinuousMatrices_1.matrix_polynomial_estimate_3 (B := B) b, ← replicateCol_mulVec, ← mulVec_mulVec] at this
      exact ⟨_, replicateCol_injective this⟩
    · rintro _ ⟨x, rfl⟩
      rw [LinearMap.mem_ker, mulVecLin_apply, mulVecLin_apply, mulVec_mulVec, Matrix.sub_mul, ad_normalized_coordinate, (isolate_weight_component _ _).2 b.2.1,
        Matrix.one_mul, sub_self, zero_mulVec]
  rw [s, show Module.finrank ℂ (of B).mulVecLin.range = _ from b.2.2, Module.finrank_fin_fun] at r
  show n - (ad L ℂ (normalized_coordinate_ratio J₀) + 1).rank = _
  rw [e]
  change (1 - ad L ℂ (normalized_coordinate_ratio J₀)).rank + _ = n at r
  omega

theorem pairing_condition_iff_profile (h : J₀ ∈ finite_scale_index.homogeneous_system_of_integral_extension L) (F : DifferentialGeneratingSystem (approximation_of_integral L) (normalized_coordinate_ratio J₀)) :
    ArithmeticMatrix.IntegralDifferentialBasis (approximation_of_integral L) (normalized_coordinate_ratio J₀) (normalized_coordinate_ratio J) (scaled_mul_mem_filtration L ℂ * of F :) ↔ absolute_value_profile_condition L J₀ J F := by
  have k := (killing_det_ne_zero (R := ℂ) h).isUnit
  refine and_congr (period_mem_substitution_relations h) (and_congr ?_ ?_)
  · show (ad L ℂ (normalized_coordinate_ratio J))ᵀ * (scaled_mul_mem_filtration L ℂ * of F) = -(scaled_mul_mem_filtration L ℂ * of F) ↔ _
    rw [← Matrix.mul_assoc, transpose_ad_mul_eq_neg_mul_ad, Matrix.neg_mul, neg_inj, Matrix.mul_assoc, ← isolate_weight_component, ← ad_normalized_coordinate]
    refine ⟨fun e => ?_, fun e => by rw [e]⟩
    rw [← nonsing_inv_mul_cancel_left _ (ad L ℂ (normalized_coordinate_ratio J) * of F) k, e, nonsing_inv_mul_cancel_left _ _ k]
  · show (scaled_mul_mem_filtration L ℂ * of F).rank = _ ↔ _
    rw [rank_mul_eq_right_of_isUnit_det _ _ k]

theorem exists_profile_system (h : J₀ ∈ finite_scale_index.homogeneous_system_of_integral_extension L) {μ : Fin n → ℂ} {B : DifferentialGeneratingSystem (approximation_of_integral L) (normalized_coordinate_ratio J₀)} (f : ArithmeticMatrix.IntegralDifferentialBasis (approximation_of_integral L) (normalized_coordinate_ratio J₀) μ B) :
    ∃ (J : Fin n → ℝ) (F : DifferentialGeneratingSystem (approximation_of_integral L) (normalized_coordinate_ratio J₀)), absolute_value_profile_condition L J₀ J F ∧ μ = normalized_coordinate_ratio J ∧ B = (scaled_mul_mem_filtration L ℂ * of F :) := by
  obtain ⟨J, -, rfl⟩ := (map_mem_valuation_subring_iff h).le f.1
  have e : B = (scaled_mul_mem_filtration L ℂ * ((scaled_mul_mem_filtration L ℂ)⁻¹ * of B) :) := (mul_nonsing_inv_cancel_left _ (of B) (killing_det_ne_zero (R := ℂ) h).isUnit).symm
  refine ⟨J, ((scaled_mul_mem_filtration L ℂ)⁻¹ * of B :), (pairing_condition_iff_profile h _).1 ?_, rfl, e⟩
  rw [e] at f
  exact f

theorem exists_transformed_coordinate_family (h : J₀ ∈ finite_scale_index.homogeneous_system_of_integral_extension L) {a : Matrix (Fin n) (Fin n) ℝ} (m : ArithmeticMatrix.real_matrix_condition (approximation_of_integral L) (normalized_coordinate_ratio J₀) a) {d : ℕ}
    {F : Fin n → Fin d → ℂ} (f : absolute_value_profile_condition L J₀ J F) : ∃ (J' : Fin n → ℝ) (F' : Fin n → Fin d → ℂ), absolute_value_profile_condition L J₀ J' F' ∧ a *ᵥ J' = J ∧
      of F = a.map ofReal * of F' ∧ (a.map ofReal)ᵀ * (scaled_mul_mem_filtration L ℂ * of F) = scaled_mul_mem_filtration L ℂ * of F' ∧
      (of F)ᴴ * scaled_mul_mem_filtration L ℂ * of F = (of F')ᴴ * scaled_mul_mem_filtration L ℂ * of F' := by
  obtain ⟨u, m, s⟩ := (substitution_relations_eq h).1 m
  obtain ⟨J', j, rfl⟩ := s.ge f.1
  have e := mul_nonsing_inv a u.isUnit
  have mm : ∀ x y : Matrix (Fin n) (Fin n) ℝ, (x * y).map ofReal = x.map ofReal * y.map ofReal := fun x y =>
    Matrix.map_mul (f := ofRealHom)
  have e1 : a.map ofReal * a⁻¹.map ofReal = 1 := by rw [← mm, e, Matrix.map_one _ ofReal_zero ofReal_one]
  have e2 := mul_eq_one_comm.1 e1
  have k : (a.map ofReal)ᵀ * scaled_mul_mem_filtration L ℂ * a.map ofReal = scaled_mul_mem_filtration L ℂ := by rw [complex_filtration_equals_real_image, ← transpose_map, ← mm, ← mm, m.scaled_mul_mem_filtration e]
  obtain ⟨F', hF⟩ : ∃ F' : Fin n → Fin d → ℂ, of F = a.map ofReal * of F' :=
    ⟨(a⁻¹.map ofReal * of F :), show _ = a.map ofReal * (a⁻¹.map ofReal * of F) by rw [← Matrix.mul_assoc, e1, Matrix.one_mul]⟩
  obtain ⟨-, f2, map_ring_bifiltration_exp_mul_exp⟩ := f
  rw [hF] at f2 map_ring_bifiltration_exp_mul_exp
  refine ⟨J', F', ⟨j, ?_, ?_⟩, rfl, hF, ?_, ?_⟩
  · rw [← Matrix.mul_assoc, ← mm, ← m J', mm, Matrix.mul_assoc, ← Matrix.mul_smul] at f2
    rw [← Matrix.one_mul (_ * of F'), ← e2, Matrix.mul_assoc, f2, ← Matrix.mul_assoc, e2, Matrix.one_mul]
  · rwa [rank_mul_eq_right_of_isUnit_det _ _ (isUnit_det_of_right_inverse e1)] at map_ring_bifiltration_exp_mul_exp
  · rw [hF, ← Matrix.mul_assoc, ← Matrix.mul_assoc, k]
  · conv_rhs => rw [← k]
    rw [hF, conjTranspose_mul, show (a.map ofReal)ᴴ = (a.map ofReal)ᵀ from Matrix.ext fun i j => by simp]
    simp only [Matrix.mul_assoc]
end ArithmeticMatrix.C
