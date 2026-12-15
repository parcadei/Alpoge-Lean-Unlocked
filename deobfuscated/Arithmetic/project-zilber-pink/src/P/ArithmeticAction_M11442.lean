import P.TraceSpanOfPairedScalars_M62493
import P.DifferentialHeightData_M96404
import P.IntegerRingCriterionOfSaturation_M57578
import P.FaithfulKillingRepresentation_M93877

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.integral_polynomial_hypothesis.A
open Matrix finite_scale_index.L finite_scale_index.E.comm_ring_condition Module
open indexed_polynomial_row (polynomial_base)
open multivariate_polynomial_analytic_hypothesis (pairing_condition_of_abs_det_le)
variable {n : ℕ} {L : IntegralLieBracket n} {K : Type} [Field K] [CharZero K] {π π' g g' : transform_compatible n K}

variable (L π π') in
structure Bou_100 : Prop where
  id : π * π = π
  uniform_bound_self_adjoint_integral_matrix : πᵀ * scaled_mul_mem_filtration L K = scaled_mul_mem_filtration L K * π
  sub : ∀ x, ad L K (π *ᵥ x) * π = π * ad L K (π *ᵥ x)
  exists_common_valuation_denominator : ∀ x, ad L K (π *ᵥ x) * π' = 0
  fixes_ad_kernel : ∀ c, ad L K c * π = 0 → π' *ᵥ c = c
  o : π * π' = 0
variable (π π') in
def coordinate_linear_map_2 : NonUnitalSubalgebra K (transform_compatible n K) where
  carrier := {X | X * π = π * X ∧ X * π' = 0}
  add_mem' a b := ⟨by rw [add_mul, mul_add, a.1, b.1], by rw [add_mul, a.2, b.2, add_zero]⟩
  zero_mem' := ⟨by simp, by simp⟩
  mul_mem' a b := ⟨by rw [mul_assoc, b.1, ← mul_assoc, a.1, mul_assoc], by rw [mul_assoc, b.2, mul_zero]⟩
  smul_mem' c _ a := ⟨by rw [smul_mul_assoc, mul_smul_comm, a.1], by rw [smul_mul_assoc, a.2, smul_zero]⟩
variable (L π π') in
def is_admissible_matrix (g : transform_compatible n K) : Prop := SurjectiveParabolicLieEndomorphism L g ∧ g * π = π * g ∧ g * π' = π'
section
omit [CharZero K]
theorem trace_orthogonality_criterion (u : (scaled_mul_mem_filtration L K).det ≠ 0) {y : complex_coordinate_condition n K} (h : ∀ x, x ⬝ᵥ scaled_mul_mem_filtration L K *ᵥ y = 0) : y = 0 :=
  eq_zero_of_mulVec_eq_zero u (funext fun i => by simpa using h (Pi.single i 1))
theorem admissible_matrix_iff : is_admissible_matrix L π π' g ↔ SurjectiveParabolicLieEndomorphism L g ∧ g - 1 ∈ coordinate_linear_map_2 π π' := and_congr_right fun _ => by
  show _ ↔ _ ∧ _
  rw [sub_mul, mul_sub, sub_mul, one_mul, mul_one, one_mul, sub_left_inj, sub_eq_zero]
theorem is_admissible_matrix.mul (a : is_admissible_matrix L π π' g) (b : is_admissible_matrix L π π' g') : is_admissible_matrix L π π' (g * g') :=
  ⟨a.1.mul b.1, by rw [mul_assoc, b.2.1, ← mul_assoc, a.2.1, mul_assoc], by rw [mul_assoc, b.2.2, a.2.2]⟩
theorem is_admissible_matrix.tendsto_of_flat_valuation_transfer : is_admissible_matrix L π π' 1 := ⟨fun x => by simp, by simp, one_mul _⟩
theorem is_admissible_matrix.pow (a : is_admissible_matrix L π π' g) (k : ℕ) : is_admissible_matrix L π π' (g ^ k) := by
  induction k with
  | zero => rw [pow_zero]; exact is_admissible_matrix.tendsto_of_flat_valuation_transfer
  | succ k ih => rw [pow_succ]; exact ih.mul a
theorem is_admissible_matrix.exi_104 (a : is_admissible_matrix L π π' g) (i : g * g' = 1) : is_admissible_matrix L π π' g' := by
  have i' := mul_eq_one_comm.1 i
  refine ⟨a.1.exi_104 i, ?_, ?_⟩
  · rw [← mul_one (g' * π), ← i, ← mul_assoc, mul_assoc g', ← a.2.1, ← mul_assoc, i', one_mul]
  · conv_lhs => rw [← a.2.2, ← mul_assoc, i', one_mul]
theorem is_admissible_matrix.exists_base_coordinates_of_galois_stable_line (a : is_admissible_matrix L π π' g) {c : complex_coordinate_condition n K} (h : π' *ᵥ c = c) : g *ᵥ c = c := by rw [← h, mulVec_mulVec, a.2.2]
variable (r : Bou_100 L π π')
include r
theorem Bou_100.pp (x : complex_coordinate_condition n K) : π *ᵥ π *ᵥ x = π *ᵥ x := by rw [mulVec_mulVec, r.id]
theorem Bou_100.linear_independent_algebraic_base_change {x : complex_coordinate_condition n K} (h : π *ᵥ x = x) : ad L K x ∈ coordinate_linear_map_2 π π' := h ▸ ⟨r.sub x, r.exists_common_valuation_denominator x⟩
theorem Bou_100.exists_integral_commutator_expansion {x y : complex_coordinate_condition n K} (h : ad L K y * π = π * ad L K y) (m : π *ᵥ x = x) : π *ᵥ ad L K y *ᵥ x = ad L K y *ᵥ x := by
  rw [mulVec_mulVec, ← h, ← mulVec_mulVec, m]
theorem Bou_100.arithmeticAction_1 {y : complex_coordinate_condition n K} (h : ad L K y * π = π * ad L K y) : ad L K (y - π *ᵥ y) * π = 0 := ext_iff_mulVec.2 fun x => by
  rw [← mulVec_mulVec, ad_sub_1, sub_mulVec, ad_mul_vec_eq_neg_swap (π *ᵥ y), mulVec_mulVec y, r.sub, ← mulVec_mulVec, ad_mul_vec_eq_neg_swap (π *ᵥ x), mulVec_neg,
    neg_neg, r.exists_integral_commutator_expansion h (r.pp x), sub_self, zero_mulVec]
theorem Bou_100.act' {x y : complex_coordinate_condition n K} (h : ad L K y * π = π * ad L K y) (m : π *ᵥ x = x) : ad L K (π *ᵥ y) *ᵥ x = ad L K y *ᵥ x := by
  have := congrArg (· *ᵥ x) (r.arithmeticAction_1 h)
  simp only [← mulVec_mulVec, m, ad_sub_1, sub_mulVec, zero_mulVec] at this
  exact (sub_eq_zero.1 this).symm
theorem Bou_100.killing_pairing_ne_zero (x y : complex_coordinate_condition n K) : (π *ᵥ x) ⬝ᵥ scaled_mul_mem_filtration L K *ᵥ y = x ⬝ᵥ scaled_mul_mem_filtration L K *ᵥ π *ᵥ y := by
  rw [← vecMul_transpose, ← dotProduct_mulVec, mulVec_mulVec, mulVec_mulVec, r.uniform_bound_self_adjoint_integral_matrix]
theorem Bou_100.pow_mul_mem_of_span_mul_le {x : complex_coordinate_condition n K} : x ∈ LinearMap.range π.mulVecLin ↔ π *ᵥ x = x := ⟨fun ⟨y, e⟩ => e ▸ r.pp y, fun h => ⟨x, h⟩⟩
theorem Bou_100.exists_simple_lie_retract : Lie.Sub L (LinearMap.range π.mulVecLin) := fun _ a _ b => r.pow_mul_mem_of_span_mul_le.2 (r.exists_integral_commutator_expansion (r.linear_independent_algebraic_base_change (r.pow_mul_mem_of_span_mul_le.1 a)).1 (r.pow_mul_mem_of_span_mul_le.1 b))
theorem Bou_100.exists_spanning_field_generators (u : (scaled_mul_mem_filtration L K).det ≠ 0) {y : complex_coordinate_condition n K} (h : ∀ x, π *ᵥ ad L K y *ᵥ π *ᵥ x = ad L K y *ᵥ π *ᵥ x) :
    ad L K y * π = π * ad L K y := ext_iff_mulVec.2 fun x => by
  rw [← mulVec_mulVec, ← mulVec_mulVec, ← h, ← sub_eq_zero, ← mulVec_sub, ← mulVec_sub]
  exact trace_orthogonality_criterion u fun w => by
    rw [← r.killing_pairing_ne_zero, ← neg_eq_zero, ← ad_skew_adjoint, ← h, r.killing_pairing_ne_zero, mulVec_sub π, r.pp, sub_self, mulVec_zero, dotProduct_zero]
theorem Bou_100.not_countable_image_ball (u : (scaled_mul_mem_filtration L K).det ≠ 0) (x : complex_coordinate_condition n K) : ad L K (π' *ᵥ x) * π = 0 ∧ π * ad L K (π' *ᵥ x) = 0 := by
  have k : ∀ y, ad L K (π' *ᵥ x) *ᵥ π *ᵥ y = 0 := fun y => by rw [ad_mul_vec_eq_neg_swap, mulVec_mulVec, r.exists_common_valuation_denominator, zero_mulVec, neg_zero]
  exact ⟨ext_iff_mulVec.2 fun y => by rw [← mulVec_mulVec, k, zero_mulVec], ext_iff_mulVec.2 fun y => by
    rw [← mulVec_mulVec, zero_mulVec]
    exact trace_orthogonality_criterion u fun z => by rw [← r.killing_pairing_ne_zero, ← neg_eq_zero, ← ad_skew_adjoint, k, zero_dotProduct]⟩
end

theorem map_lift_mul_vec (φ : K →ₗ[ℚ] ℚ) (A : transform_compatible n ℚ) (y : complex_coordinate_condition n K) : φ ∘ (intermediate_field_of_polynomial_hypotheses K A *ᵥ y) = A *ᵥ (φ ∘ y) := funext fun i => by
  simp [mulVec, dotProduct, ← Rat.smul_def]
theorem map_rat_ad (x : complex_coordinate_condition n ℚ) : intermediate_field_of_polynomial_hypotheses K (ad L ℚ x) = ad L K fun i => (x i : K) := map_matrix_ad _ x
theorem cast_matrix_mul_vec (A : transform_compatible n ℚ) (x : complex_coordinate_condition n ℚ) : (intermediate_field_of_polynomial_hypotheses K A *ᵥ fun i => (x i : K)) = fun i => ((A *ᵥ x) i : K) := map_matrix_mul_vec_1 _ A x
theorem Bou_100.map {π π' : transform_compatible n ℚ} (r : Bou_100 L π π') (K : Type) [Field K] [CharZero K] : Bou_100 L (intermediate_field_of_polynomial_hypotheses K π) (intermediate_field_of_polynomial_hypotheses K π') := by
  have k : ∀ x, ad L K (intermediate_field_of_polynomial_hypotheses K π *ᵥ x) ∈ coordinate_linear_map_2 (intermediate_field_of_polynomial_hypotheses K π) (intermediate_field_of_polynomial_hypotheses K π') := fun x =>
    (Submodule.span_le (p := (coordinate_linear_map_2 (intermediate_field_of_polynomial_hypotheses K π) (intermediate_field_of_polynomial_hypotheses K π')).toSubmodule.comap (matrix_to_derivation_polynomial L K ∘ₗ (intermediate_field_of_polynomial_hypotheses K π).mulVecLin))).2 (by
      rintro _ ⟨x, -, rfl⟩
      show ad L K (intermediate_field_of_polynomial_hypotheses K π *ᵥ _) ∈ coordinate_linear_map_2 _ _
      rw [cast_matrix_mul_vec, ← map_rat_ad]
      exact ⟨by rw [← map_mul, r.sub, map_mul], by rw [← map_mul, r.exists_common_valuation_denominator, map_zero]⟩) ((mem_rat_span_iff_forall_linear (U := ⊤)).2 fun _ => trivial)
  refine ⟨by rw [← map_mul, r.id], by rw [← map_scaled_matrix (Rat.castHom K), ← matrix_extension_transpose_1, ← map_mul, r.uniform_bound_self_adjoint_integral_matrix, map_mul], fun x => (k x).1,
    fun x => (k x).2, fun c h => funext fun i => sub_eq_zero.1 ((forall_dual_apply_eq_zero_iff ℚ _).1 fun φ => ?_),
    by rw [← map_mul, r.o, map_zero]⟩
  rw [map_sub, sub_eq_zero]
  refine congrFun ((map_lift_mul_vec φ π' c).trans (r.fixes_ad_kernel _ (ext_iff_mulVec.2 fun x => ?_))) i
  rw [← mulVec_mulVec, ad_mul_vec_eq_neg_swap, ← map_lift_mul_vec, map_rat_ad, ← cast_matrix_mul_vec, ad_mul_vec_eq_neg_swap, mulVec_mulVec, h, zero_mulVec, zero_mulVec, neg_zero, neg_eq_zero]
  exact funext fun _ => φ.map_zero
theorem is_admissible_matrix.map {π π' g : transform_compatible n ℚ} (a : is_admissible_matrix L π π' g) (K : Type) [Field K] [CharZero K] : is_admissible_matrix L (intermediate_field_of_polynomial_hypotheses K π) (intermediate_field_of_polynomial_hypotheses K π') (intermediate_field_of_polynomial_hypotheses K g) :=
  ⟨parabolic_automorphism_map _ a.1, by rw [← map_mul, a.2.1, map_mul], by rw [← map_mul, a.2.2]⟩

theorem exists_complementary_projections (count_le_succ_height_mul_pi : F.lie_trace_nondegeneracy) (lie_normalizer_reduction_1 : F.lie_normalizer_reduction_2) {D : IsHypersurfacePresentation} {U y} (t : D.ultrafilter_bounded U y) : ∃ π π', Bou_100 D.L π π' ∧ (∀ x, x ∈ U ↔ π *ᵥ x = x) ∧
    ∀ x, x ∈ D.exists_common_valuation_denominator U ↔ π' *ᵥ x = x := by
  have u := killing_det_ne_zero (R := ℚ) D.mem
  obtain ⟨N, is_compatible_lie_extension, hN⟩ := (count_le_succ_height_mul_pi D U _ t.1).1
  choose b evr_100 blm_100 using fun j => hN (Pi.single j 1)
  have N' : (N : ℚ) ≠ 0 := Nat.cast_ne_zero.2 is_compatible_lie_extension.ne'
  obtain ⟨π, m, k⟩ : ∃ π : transform_compatible D.n ℚ, (∀ x, π *ᵥ x ∈ U) ∧ ∀ x ∈ U, scaled_mul_mem_filtration D.L ℚ *ᵥ x = πᵀ *ᵥ scaled_mul_mem_filtration D.L ℚ *ᵥ x :=
    ⟨of fun i j => (N : ℚ)⁻¹ * prime_dvd_of_deriv_eq_zero_of_residue_eq_zero (b j) i, fun x => by
      rw [mulVec_eq_sum]; exact sum_mem fun j _ => U.smul_of_tower_mem _ (U.smul_mem (N : ℚ)⁻¹ (evr_100 j)), fun x a => funext fun j => by
      have := blm_100 j x a
      rw [sub_dotProduct, sub_eq_zero, smul_dotProduct, show prime_dvd_of_deriv_eq_zero_of_residue_eq_zero (Pi.single j 1) = Pi.single j 1 from funext fun i => by
        simp [prime_dvd_of_deriv_eq_zero_of_residue_eq_zero, Pi.single_apply], single_one_dotProduct] at this
      show _ = ((N : ℚ)⁻¹ • prime_dvd_of_deriv_eq_zero_of_residue_eq_zero (b j)) ⬝ᵥ _
      rw [smul_dotProduct, ← this, inv_smul_smul₀ N']⟩
  have e : scaled_mul_mem_filtration D.L ℚ * π = πᵀ * scaled_mul_mem_filtration D.L ℚ * π := ext_iff_mulVec.2 fun x => by simpa only [← mulVec_mulVec] using k _ (m x)
  have uniform_bound_self_adjoint_integral_matrix : πᵀ * scaled_mul_mem_filtration D.L ℚ = scaled_mul_mem_filtration D.L ℚ * π := by
    have := congrArg transpose e
    rwa [transpose_mul, transpose_mul, transpose_mul, transpose_transpose, scaled_mul_mem_filtration_transpose, ← mul_assoc, ← e] at this
  have kf : ∀ x y, (π *ᵥ x) ⬝ᵥ scaled_mul_mem_filtration D.L ℚ *ᵥ y = x ⬝ᵥ scaled_mul_mem_filtration D.L ℚ *ᵥ π *ᵥ y := fun x y => by
    rw [← vecMul_transpose, ← dotProduct_mulVec, mulVec_mulVec, mulVec_mulVec, uniform_bound_self_adjoint_integral_matrix]
  have f : ∀ x ∈ U, π *ᵥ x = x := fun x a => sub_eq_zero.1 (eq_zero_of_mulVec_eq_zero u (by
    rw [mulVec_sub, k x a, mulVec_mulVec, mulVec_mulVec, uniform_bound_self_adjoint_integral_matrix, sub_self]))
  obtain ⟨p, hp⟩ := (D.exists_common_valuation_denominator U).subtype.exists_leftInverse_of_injective (Submodule.ker_subtype _)
  obtain ⟨π', m', f'⟩ : ∃ π' : transform_compatible D.n ℚ, (∀ x, π' *ᵥ x ∈ D.exists_common_valuation_denominator U) ∧ ∀ x ∈ D.exists_common_valuation_denominator U, π' *ᵥ x = x :=
    ⟨LinearMap.toMatrix' (Submodule.subtype _ ∘ₗ p), fun z => by rw [LinearMap.toMatrix'_mulVec]; exact (p z).2, fun z hz => by
      rw [LinearMap.toMatrix'_mulVec]; exact congrArg Subtype.val (LinearMap.congr_fun hp ⟨z, hz⟩)⟩
  refine ⟨π, π', ⟨ext_iff_mulVec.2 fun x => by rw [← mulVec_mulVec, f _ (m x)], uniform_bound_self_adjoint_integral_matrix, fun x => ext_iff_mulVec.2 fun z => ?_,
    fun x => ext_iff_mulVec.2 fun z => by rw [← mulVec_mulVec, mem_matrix_centralizer_iff.1 (m' z) _ (m x), zero_mulVec], fun c h => f' c (mem_matrix_centralizer_iff.2
      fun x a => by rw [ad_mul_vec_eq_neg_swap, ← f x a, mulVec_mulVec, h, zero_mulVec, neg_zero]), ext_iff_mulVec.2 fun z => ?_⟩,
    fun x => ⟨f x, fun h => h ▸ m x⟩, fun x => ⟨f' x, fun h => h ▸ m' x⟩⟩
  · rw [← mulVec_mulVec, ← mulVec_mulVec, ← f _ (t.1.2.1 _ (m x) _ (m z)), ← sub_eq_zero, ← mulVec_sub, ← mulVec_sub]
    exact trace_orthogonality_criterion u fun w => by
      rw [← kf, ← neg_eq_zero, ← ad_skew_adjoint, ← f _ (t.1.2.1 _ (m x) _ (m w)), kf, mulVec_sub π, f _ (m z), sub_self, mulVec_zero,
        dotProduct_zero]
  · rw [← mulVec_mulVec, zero_mulVec]
    refine trace_orthogonality_criterion u fun w => ?_
    rw [← kf]
    have a := ((lie_normalizer_reduction_1 D U y).2 t).2.1.ge (m w)
    generalize π *ᵥ w = v at a
    induction a using Submodule.span_induction with
    | mem v a => obtain ⟨x, a, x', -, rfl⟩ := a; rw [ad_skew_adjoint, mem_matrix_centralizer_iff.1 (m' z) x a, mulVec_zero, dotProduct_zero, neg_zero]
    | zero => exact zero_dotProduct _
    | add _ _ _ _ a b => rw [add_dotProduct, a, b, add_zero]
    | smul _ _ _ a => rw [smul_dotProduct, a, smul_zero]

omit [CharZero K] in
theorem admissible_of_surjective_on_fixed_space (r : Bou_100 L π π') (u : (scaled_mul_mem_filtration L K).det ≠ 0) (a : SurjectiveParabolicLieEndomorphism L g) (i : g * g' = 1) (h : ∀ x, π *ᵥ x = x → π *ᵥ g *ᵥ x = g *ᵥ x)
    (h' : ∀ x, π *ᵥ x = x → ∃ y, π *ᵥ y = y ∧ g *ᵥ y = x) (c : g * π' = π') : is_admissible_matrix L π π' g :=
  ⟨a, ext_iff_mulVec.2 fun x => by
    rw [← mulVec_mulVec, ← mulVec_mulVec, ← h _ (r.pp x), ← sub_eq_zero, ← mulVec_sub, ← mulVec_sub]
    refine trace_orthogonality_criterion u fun w => ?_
    obtain ⟨y, e, e'⟩ := h' _ (r.pp w)
    rw [← r.killing_pairing_ne_zero, ← e', ← vecMul_transpose, ← dotProduct_mulVec, mulVec_mulVec, mulVec_mulVec, a.scaled_mul_mem_filtration i, ← e, r.killing_pairing_ne_zero, mulVec_sub π, r.pp,
      sub_self, mulVec_zero, dotProduct_zero], c⟩

theorem exists_integer_matrix_clear_denominators (A : transform_compatible n ℚ) : ∃ (d : ℤ) (P : transform_compatible n ℤ), d ≠ 0 ∧ local_parameter ℚ P = (d : ℚ) • A := by
  obtain ⟨⟨d, d0⟩, hd⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors ℤ) fun p : Fin n × Fin n => A p.1 p.2
  choose T hT using hd
  exact ⟨d, of fun i j => T (i, j), nonZeroDivisors.ne_zero d0, Matrix.ext fun i j => by simpa using hT (i, j)⟩
theorem vanish_of_conjugate_period_zeros (f : transform_compatible n ℚ →ₗ[ℚ] ℚ) {A : transform_compatible n ℤ} (h : ∀ N : ℕ, 0 < N → ∃ B, ConjugatePeriodLattice N A B ∧ f (local_parameter ℚ B) = 0) : f (local_parameter ℚ A) = 0 := by
  obtain ⟨d, P, d0, e⟩ := exists_integer_matrix_clear_denominators (of fun i j => f (single i j 1))
  have k : ∀ B : transform_compatible n ℤ, d * f (local_parameter ℚ B) = (∑ i, ∑ j, B i j * P i j : ℤ) := fun B => by
    rw [matrix_eq_sum_single (local_parameter ℚ B)]
    simp only [map_sum, Finset.mul_sum, Int.cast_sum, Int.cast_mul]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [show (P i j : ℚ) = d * f (single i j 1) from congrFun (congrFun e i) j, mul_left_comm, ← smul_eq_mul (B i j : ℚ), ← map_smul,
      smul_single, smul_eq_mul, mul_one]
    rfl
  refine (mul_eq_zero.1 ((k A).trans (Int.cast_eq_zero.2 ?_))).resolve_left (Int.cast_ne_zero.2 d0)
  obtain ⟨B, c, z⟩ := h _ (Nat.succ_pos (∑ i, ∑ j, A i j * P i j).natAbs)
  have e1 := k (A - B)
  rw [map_sub, map_sub, z, sub_zero, k, Int.cast_inj] at e1
  exact Int.eq_zero_of_dvd_of_natAbs_lt_natAbs (Dvd.dvd.trans (Finset.dvd_sum fun i _ => Finset.dvd_sum fun j _ =>
    (c i j).mul_right (P i j)) e1.symm.dvd) (Nat.lt_succ_self _)

def lie_submodule_condition : Prop := ∀ (D : IsHypersurfacePresentation) U y π π', D.ultrafilter_bounded U y → Bou_100 D.L π π' → (∀ x, x ∈ U ↔ π *ᵥ x = x) → (∀ x, x ∈ D.exists_common_valuation_denominator U ↔ π' *ᵥ x = x) →
  ∀ x ∈ U, ad D.L ℚ x ∈ Submodule.span ℚ {A | ∃ γ ∈ D.norm_kronecker_eq_mul 3, is_admissible_matrix D.L π π' (exists_congruent_lift_of_small_coordinates ℚ γ) ∧ A = exists_congruent_lift_of_small_coordinates ℚ γ - 1}
open fib_100 fib_100.analytic_derivative_condition_6 finite_scale_index.local_approximation_bound in
theorem matrix_reduction_of_common_zero_estimates (S : DerivationEmbeddingInvariance) (base : absolute_value_hypothesis) (homogeneous_pullback_vanishing : bounded_relation_of_valuation_cover) (sum_range_mul_projector : local_approximation_bound) (alg : alg_of_size_of_invariant_siegel_quot) (lie_normalizer_reduction_1 : F.lie_normalizer_reduction_2) (lie_compatible_arithmetic_action : F.continuous_polynomial_condition_36) (definable_of_prime_presentations : F.exists_general_position_point_in_open) (coordinate_bound_of_growth : F.mv_polynomial_elimination_property)
    (hx : RationalBoxApproximation.analytic_differential_condition_7) (c1 : exists_dvd_of_box_dimension) (c2 : F.card_common_zeros_le_of_not_dvd) (integer_ring_criterion_of_saturation : exists_small_kernel_vector_3) : lie_submodule_condition := by
  intro D U y π π' ht r mU polynomial_scale_index
  have u := killing_det_ne_zero (R := ℚ) D.mem
  obtain ⟨_, θ, 𝒯, b⟩ := base D 3 three_pos dvd_rfl
  replace alg := alg D 3 _ θ 𝒯 three_pos dvd_rfl b
  have PositiveCartanMatrix := (alg U y ht.1).1
  obtain ⟨B, h, U', hB, hh, ⟨w, hw, wei_121⟩, local_orbit_comparison, minimal_relation_of_independent_eval, inu_100, mono⟩ := sum_range_mul_projector D 3 _ θ 𝒯 three_pos dvd_rfl b _ PositiveCartanMatrix
  obtain ⟨⟨T, s1, s2⟩, mul_vec_eq_zero_of_det_ne_zero⟩ := (homogeneous_pullback_vanishing D 3 _ θ 𝒯 three_pos dvd_rfl b _).1 (one_add_sqrt_le_two hh)
  obtain ⟨f, f1, z, map_zeta_ratio_inv_action, determinant_product_equations_of_fintype⟩ : ∃ f ∈ T, ∃ z ∈ D.analytic_sequence_of_auxiliary_hypotheses U y, f z ≠ 0 := by
    by_contra! k
    exact wei_121 (mul_vec_eq_zero_of_det_ne_zero.subset (orbit_locus_mono (fun z a => s2.symm.subset ⟨a.1, fun f l => k f l z a⟩) hw)).2
  obtain ⟨O, def_101, ist_100⟩ := continuousOn_iff'.1 ((hx D).2.1 f (s1 f1).1).1 {0}ᶜ isOpen_compl_singleton
  obtain ⟨x, x1, hg⟩ := definable_of_prime_presentations D U y O ht.1 def_101 ⟨z, (ist_100.subset ⟨determinant_product_equations_of_fintype, map_zeta_ratio_inv_action.1⟩).1, map_zeta_ratio_inv_action⟩
  obtain ⟨ε, a, x', hx', ex⟩ := local_orbit_comparison x (subset_group_saturation _ _ hg.1) fun h0 => (ist_100.symm.subset ⟨x1, hg.1.1⟩).1 ((s2.subset ⟨hg.1.1, h0⟩).2 f f1)
  have is_degree_bound := hB.trans (closed_subset PositiveCartanMatrix.1)
  have m₂ := ((S.C D).one x' (is_degree_bound hx') x fun _ => ε.1).2 ⟨ε, a, ex, fun _ _ => conjugate_period_lattice_refl⟩
  obtain ⟨δ, a', ⟨t, t1, t2⟩, lie_comparison_of_sequence_inclusion⟩ := integer_ring_criterion_of_saturation D (graded_matrix_ring (S.C D)) _ x' x _ U y B (c1 D _) m₂ ht.1 hx' is_degree_bound minimal_relation_of_independent_eval fun b k =>
    ⟨b, hB k, conjugate_orbit_level_three (T := graded_matrix_ring (S.C D)) (N := 3) (v := fun _ => 1) m₂ ⟨fun _ => 1, ((S.C D).one b (is_degree_bound k) b _).2
      ⟨1, one_mem _, (local_approximation_bound.one_matrix_action b).symm, fun _ _ => conjugate_period_lattice_refl⟩, conjugate_period_lattice_refl⟩⟩
  rw [inverse_action_image_eq (hg.2 δ⁻¹ (inv_mem a') (by rwa [← t2, inverse_arithmetic_action_cancel]))] at lie_comparison_of_sequence_inclusion
  have key : ∀ v ∈ U'.map (inv_height_bound_iff_mul_mem ε).mulVecLin, ad D.L ℚ v ∈
      Submodule.span ℚ {A | ∃ γ ∈ D.norm_kronecker_eq_mul 3, is_admissible_matrix D.L π π' (exists_congruent_lift_of_small_coordinates ℚ γ) ∧ A = exists_congruent_lift_of_small_coordinates ℚ γ - 1} := by
    rintro _ ⟨v, mv, rfl⟩
    obtain ⟨_, c, γ, hγ, e⟩ := mono v mv
    refine (congruent_lift_transformation (algebraic_adjoin_of_dimension_gap a) v).symm ▸ ?_
    rw [e, Matrix.mul_sum, Matrix.sum_mul]
    refine sum_mem fun i _ => ?_
    have m := mul_mem (mul_mem a (hγ i).1) (inv_mem a)
    rw [mul_smul_comm, smul_mul_assoc, mul_sub, sub_mul, mul_one, (lift_mul_inv_and_inv_mul ε).1, ← lift_mul_eq_lift_add, ← lift_mul_eq_lift_add]
    refine Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, m, admissible_matrix_iff.2 ⟨mul_ad_eq_ad_mul (algebraic_adjoin_of_dimension_gap m), ?_⟩, rfl⟩)
    refine (Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff (coordinate_linear_map_2 π π').toSubmodule _).1 fun φ hφ => ?_
    have := vanish_of_conjugate_period_zeros φ (A := (ε * γ i * ε⁻¹).1 - 1) fun N p => by
      obtain ⟨_, monodromy_sup, v, m₁, c⟩ := lie_comparison_of_sequence_inclusion N p _ ((hγ i).2 x' hx')
      obtain ⟨β, combine_algebra_blocks, rfl, c'⟩ := ((S.C D).one _ (is_degree_bound ((hγ i).2 x' hx')) _ v).1 m₁
      have m' := mul_mem (mul_mem combine_algebra_blocks (hγ i).1) (inv_mem a)
      obtain ⟨g1, g2⟩ := c2 D U y _ m' ht (hg.2 _ m' (by rwa [ex, local_approximation_bound.matrix_mul_action_eq_comp_apply, inverse_arithmetic_action_cancel, local_approximation_bound.matrix_mul_action_eq_comp_apply]))
      refine ⟨(β * γ i * ε⁻¹).1 - 1, fun p' q => ?_, (Submodule.mem_dualAnnihilator φ).1 hφ _ ?_⟩
      · rw [sub_sub_sub_cancel_right]
        exact conjugate_period_lattice_mul (conjugate_period_lattice_mul (conjugate_period_lattice_trans (is_symm_congr c) (c' N p)) conjugate_period_lattice_refl) conjugate_period_lattice_refl p' q
      · rw [map_sub, map_one]
        exact (admissible_matrix_iff.1 (admissible_of_surjective_on_fixed_space r u (mul_ad_eq_ad_mul (algebraic_adjoin_of_dimension_gap m')) (lift_mul_inv_and_inv_mul _).1 (fun x m => (mU _).1 (g1.le ⟨x, (mU x).2 m, rfl⟩))
          (fun x m => (g1.ge ((mU x).2 m)).imp fun _ k => ⟨(mU _).1 k.1, k.2⟩) (ext_iff_mulVec.2 fun x => by
            rw [← mulVec_mulVec]; exact g2 _ ((polynomial_scale_index _).2 (r.fixes_ad_kernel _ (r.not_countable_image_ball u x).1))))).2
    rwa [map_sub, map_one] at this
  have iso := fun γ (m : γ ∈ D.norm_kronecker_eq_mul 3) => lie_compatible_arithmetic_action D D _ U' x' ((canonical_heights D 3).2 γ (algebraic_adjoin_of_dimension_gap m)) (inu_100 x' hx').1.1
  have li : ∀ v ∈ U'.map (inv_height_bound_iff_mul_mem ε).mulVecLin, ad D.L ℚ v ∈ coordinate_linear_map_2 π π' := fun v m =>
    (Submodule.span_le (p := (coordinate_linear_map_2 π π').toSubmodule)).2 (by rintro _ ⟨γ, -, k, rfl⟩; exact (admissible_matrix_iff.1 k).2) (key v m)
  have le : U'.map (inv_height_bound_iff_mul_mem ε).mulVecLin ≤ U := ((lie_normalizer_reduction_1 D _ _).2 ((iso ε a).2.2.2.2 (inu_100 x' hx').1)).2.1.ge.trans (Submodule.span_le.2 (by
    rintro _ ⟨v, m, v', m', rfl⟩
    have e := congrArg (· *ᵥ (v' - π *ᵥ v')) (li v m).2
    simp only [← mulVec_mulVec, r.fixes_ad_kernel _ (r.arithmeticAction_1 (li v' m').1), zero_mulVec] at e
    rw [mulVec_sub, sub_eq_zero] at e
    exact (mU _).2 (by rw [e]; exact r.exists_integral_commutator_expansion (li v m).1 (r.pp v'))))
  obtain ⟨γ, m, s⟩ := (coordinate_bound_of_growth D U' x' (inu_100 x' hx').1.1).2 3 U y ht.1 ((subset_group_saturation _ _).trans ((PositiveCartanMatrix.2.2 _ _ (alg U' x' (inu_100 x' hx').1.1).1.1
    (one_add_sqrt_le_two hh) fun t a => (em (h t = 0)).elim (fun z => .inr ⟨closed_subset PositiveCartanMatrix.1 a, z⟩)
      fun z => .inl (orbit_locus_mono (inu_100 x' hx').2 (local_orbit_comparison t a z))).resolve_right fun s => wei_121 (s hw).2))
  have q : exists_positive_trace_ratio (inv_height_bound_iff_mul_mem γ) = exists_congruent_lift_of_small_coordinates ℝ γ := E.ContinuousPrimeFamilies.map_integral_transform γ
  have := Submodule.finrank_mono (((lie_normalizer_reduction_1 D U y).2 ht).2.2 _ _ (iso γ m).1 (by rw [← (iso γ m).2.1, q]; exact s))
  rw [minor_rank_image_eq, ← minor_rank_image_eq ε U'] at this
  exact Submodule.eq_of_le_of_finrank_le le this ▸ key

inductive IntegerEigenvalueFiltration (H : transform_compatible n K) : complex_coordinate_condition n K → Prop
  | z : IntegerEigenvalueFiltration H 0
  | s (k : ℤ) (v : complex_coordinate_condition n K) : IntegerEigenvalueFiltration H (H *ᵥ v - (k : K) • v) → IntegerEigenvalueFiltration H v
theorem integer_eigenvalue_filtration_of_nilpotent {E F H : transform_compatible n K} (h1 : E * F - F * E = H) (h2 : H * E - E * H = (2 : K) • E) (nil : IsNilpotent E) (v : complex_coordinate_condition n K) :
    IntegerEigenvalueFiltration H v := by
  obtain ⟨m, e⟩ := nil
  have common_divisor_coordinates : E * H = H * E - (2 : K) • E := by rw [← h2, sub_sub_cancel]
  have sh : ∀ (c : K) v, E *ᵥ (H *ᵥ v - c • v) = H *ᵥ E *ᵥ v - (c + 2) • E *ᵥ v := fun c v => by
    rw [mulVec_sub, mulVec_mulVec, common_divisor_coordinates, sub_mulVec, smul_mulVec, mulVec_smul, add_smul, ← mulVec_mulVec]; abel
  have exists_valuation_comparison_family : ∀ (i : ℕ) u, E ^ (i + 1) *ᵥ F *ᵥ u = F *ᵥ E *ᵥ E ^ i *ᵥ u + ((i : K) + 1) • (H *ᵥ E ^ i *ᵥ u - (i : K) • E ^ i *ᵥ u) :=
    fun i u => by
    have b : ∀ w, E *ᵥ F *ᵥ w = F *ᵥ E *ᵥ w + H *ᵥ w := fun w => by
      rw [← h1, sub_mulVec, mulVec_mulVec, mulVec_mulVec, add_sub_cancel]
    induction i with
    | zero => simpa only [zero_add, pow_one, pow_zero, one_mulVec, Nat.cast_zero, one_smul, zero_smul, sub_zero] using b u
    | succ i ih =>
      rw [pow_succ' E (i + 1), ← mulVec_mulVec, ih, mulVec_add, b, mulVec_smul, sh, pow_succ' E i, ← mulVec_mulVec, Nat.cast_succ]
      module
  have com_109 : ∀ j i, i + j = m → ∀ u, E *ᵥ E ^ i *ᵥ u = 0 → IntegerEigenvalueFiltration H (E ^ i *ᵥ u) := fun j => by
    induction j with
    | zero => rintro i rfl u -; rw [show E ^ i = 0 from e, zero_mulVec]; exact .z
    | succ j ih =>
      intro i hi u z
      have e1 : E ^ (i + 1) *ᵥ (((i : K) + 1)⁻¹ • F *ᵥ u) = H *ᵥ E ^ i *ᵥ u - (i : K) • E ^ i *ᵥ u := by
        rw [mulVec_smul, exists_valuation_comparison_family, z, mulVec_zero, zero_add, inv_smul_smul₀ (Nat.cast_add_one_ne_zero i)]
      refine .s i _ ?_
      rw [Int.cast_natCast, ← e1]
      exact ih _ (by omega) _ (by rw [e1, sh, z, mulVec_zero, smul_zero, sub_zero])
  have shifted_commutator_sandwich_eq_zero : ∀ w, IntegerEigenvalueFiltration H w → ∀ v, E *ᵥ v = w → IntegerEigenvalueFiltration H v := fun w a => by
    induction a with
    | z => exact fun v z => by simpa using com_109 m 0 (zero_add m) v (by simpa using z)
    | s k w _ ih => rintro v rfl; exact .s (k - 2) v (ih _ (by rw [sh]; push_cast; rw [sub_add_cancel]))
  have mul_106 : ∀ (j : ℕ) v, E ^ j *ᵥ v = 0 → IntegerEigenvalueFiltration H v := fun j => by
    induction j with
    | zero => exact fun v z => by rw [pow_zero, one_mulVec] at z; exact z ▸ .z
    | succ j ih => exact fun v z => shifted_commutator_sandwich_eq_zero _ (ih _ (by rwa [mulVec_mulVec, ← pow_succ])) v rfl
  exact mul_106 m v (by rw [e, zero_mulVec])
omit [CharZero K] in
theorem mem_sup_generalized_integer_eigenspaces {H : transform_compatible n K} {v : complex_coordinate_condition n K} (h : IntegerEigenvalueFiltration H v) : v ∈ ⨆ k : ℤ, End.maxGenEigenspace (toLin' H) k := by
  induction h with
  | z => exact zero_mem _
  | s k v _ ih =>
    obtain ⟨S, hS⟩ : ∃ S, S = ⨆ k : ℤ, End.maxGenEigenspace (toLin' H) k := ⟨_, rfl⟩
    obtain ⟨f, hf⟩ : ∃ f : End K (complex_coordinate_condition n K), f = toLin' H - (k : K) • 1 := ⟨_, rfl⟩
    have st : S.map f ≤ S := by
      rw [hS, Submodule.map_iSup]
      exact iSup_mono fun j => Submodule.map_le_iff_le_comap.2 (End.mapsTo_maxGenEigenspace_of_comm
        (hf ▸ (Commute.refl _).sub_right ((Commute.one_right _).smul_right _)) _)
    obtain ⟨_, ⟨j, rfl⟩, exi_136⟩ := (wellFounded_lt (α := polynomial_base n K)).has_min (Set.range fun j : ℕ => S.map (f ^ j)) ⟨_, 0, rfl⟩
    obtain ⟨u, mu, e⟩ := (eq_of_le_of_not_lt (show S.map (f ^ (j + 1)) ≤ S.map (f ^ j) by
      rw [pow_succ, End.mul_eq_comp, Submodule.map_comp]; exact Submodule.map_mono st) (exi_136 _ ⟨j + 1, rfl⟩)).ge
      ⟨f v, by rw [hS, hf]; exact ih, rfl⟩
    rw [← sub_add_cancel v u]
    exact add_mem (Submodule.mem_iSup_of_mem k ((End.mem_maxGenEigenspace _ _ _).2 ⟨j + 1, by
      rw [← hf, map_sub, e, pow_succ, End.mul_apply, sub_self]⟩)) (hS ▸ mu)

theorem exists_adjoint_grading {J : complex_coordinate_condition n ℝ} (blo_104 : J ∈ homogeneous_system_of_integral_extension L) (r : Bou_100 L π π') {Z : complex_coordinate_condition n K} (m : π *ᵥ Z = Z) (nil : IsNilpotent (ad L K Z)) :
    ∃ h, ad L K h ∈ coordinate_linear_map_2 π π' ∧ ⨆ k, DifferentialHeightData (ad L K h) k = ⊤ ∧ Z ∈ DifferentialHeightData (ad L K h) 2 := by
  classical
  obtain ⟨z, hz⟩ := growth_subalgebra.coordinate_relation_set.exists_ad_sq_mul_vec_eq (killing_det_ne_zero blo_104) nil
  obtain ⟨h, hh⟩ : ∃ h, h = ad L K Z *ᵥ ((-2 : K) • π *ᵥ z) := ⟨_, rfl⟩
  have c := (r.linear_independent_algebraic_base_change m).1
  have int_109 : ad L K h *ᵥ Z = (2 : K) • Z := by
    rw [ad_mul_vec_eq_neg_swap, hh, mulVec_smul, mulVec_smul, mulVec_mulVec z, c, mulVec_mulVec, ← mul_assoc, c, mul_assoc, ← mulVec_mulVec, hz, m,
      neg_smul, neg_neg]
  have li := r.linear_independent_algebraic_base_change (x := h) (hh ▸ r.exists_integral_commutator_expansion c (by rw [mulVec_smul, r.pp]))
  obtain ⟨W, hW⟩ : ∃ W : ℤ → polynomial_base n K, W = fun k : ℤ => End.maxGenEigenspace (toLin' (ad L K h)) k := ⟨_, rfl⟩
  have top : ⨆ k, W k = ⊤ := eq_top_iff.2 fun v _ => hW ▸ mem_sup_generalized_integer_eigenspaces (integer_eigenvalue_filtration_of_nilpotent ((ad_mul_vec_eq_commutator _ _).symm.trans (congrArg _ hh.symm))
    (by rw [← ad_mul_vec_eq_commutator, int_109, ad_smul_of_comm_ring]) nil v)
  have int := DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top
    (hW ▸ (End.independent_maxGenEigenspace _).comp Int.cast_injective) top
  obtain ⟨S, hS⟩ : ∃ S : transform_compatible n K, ∀ k, ∀ w ∈ W k, S *ᵥ w = (k : K) • w :=
    ⟨LinearMap.toMatrix' (DirectSum.toModule K ℤ _ (fun k => (k : K) • (W k).subtype) ∘ₗ
      (LinearEquiv.ofBijective (DirectSum.coeLinearMap W) int).symm.toLinearMap), fun k w m => by
      rw [LinearMap.toMatrix'_mulVec, LinearMap.comp_apply, LinearEquiv.coe_coe, (LinearEquiv.symm_apply_eq _).2
        (show w = _ from (DirectSum.coeLinearMap_lof W k ⟨w, m⟩).symm), DirectSum.toModule_lof]
      rfl⟩
  have ex : ∀ B C : transform_compatible n K, (∀ k, ∀ w ∈ W k, B *ᵥ w = C *ᵥ w) → B = C := fun B C e => ext_iff_mulVec.2 fun w =>
    (top.ge.trans (iSup_le (a := LinearMap.eqLocus B.mulVecLin C.mulVecLin) e)) (x := w) trivial
  have exists_integral_commutator_expansion : ∀ i j, ∀ x ∈ W i, ∀ y ∈ W j, ad L K x *ᵥ y ∈ W (i + j) := fun i j x a y b => by
    letI := LT.mul_mem_both L K; letI := LT.la L K
    rw [hW] at a b ⊢
    simp only [Int.cast_add]
    exact LieModule.lie_mem_maxGenEigenspace_toEnd (R := K) (x := h) a b
  have ev : ∀ (k : ℤ) w, ad L K h *ᵥ w = (k : K) • w → w ∈ W k := fun k w e => hW ▸ (End.mem_maxGenEigenspace _ _ _).2
    ⟨1, by rw [pow_one]; exact sub_eq_zero.2 e⟩
  obtain ⟨y, rfl⟩ := exists_ad_eq_of_derivation blo_104 (δ := S) fun x => ex _ _ fun j w b => by
    have := ex (ad L K w * S) (S * ad L K w - (j : K) • ad L K w) fun i x a => by
      rw [sub_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, hS _ _ a, hS _ _ (exists_integral_commutator_expansion j i w b x a), mulVec_smul, smul_mulVec, Int.cast_add,
        add_smul, add_sub_cancel_left]
    rw [ad_mul_vec_eq_neg_swap, mulVec_mulVec, this, sub_mulVec, sub_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, ← mulVec_mulVec, hS _ _ b, ad_mul_vec_eq_neg_swap w,
      mulVec_smul, smul_mulVec, ad_mul_vec_eq_neg_swap w, mulVec_neg, smul_neg]
    abel
  refine ⟨y, ⟨ex _ _ fun k w a => ?_, ext_iff_mulVec.2 fun x => ?_⟩, eq_top_iff.2 (top.ge.trans (iSup_mono fun k w a =>
    fixed_or_fixed_iff_ad_eigenvalue.2 (hS k w a))), fixed_or_fixed_iff_ad_eigenvalue.2 (hS 2 Z (ev 2 Z (by rw [int_109, Int.cast_ofNat])))⟩
  · rw [← mulVec_mulVec, ← mulVec_mulVec, hS k w a, mulVec_smul]
    refine hS k _ ?_
    rw [hW] at a ⊢
    exact End.mapsTo_maxGenEigenspace_of_comm (g := toLin' π) (LinearMap.ext fun x => by
      simp only [End.mul_apply, toLin'_apply, mulVec_mulVec, li.1]) _ a
  · rw [← mulVec_mulVec, hS 0 _ (ev 0 _ (by rw [mulVec_mulVec, li.2]; simp))]
    simp

open LieAlgebra LieSubalgebra LieModule in
theorem trace_form_nondegenerate_consequence {𝔤 M : Type} [LieRing 𝔤] [LieAlgebra K 𝔤] [FiniteDimensional K 𝔤] [AddCommGroup M] [Module K M] [LieRingModule 𝔤 M]
    [LieModule K 𝔤 M] [FiniteDimensional K M] (nd : ∀ y : 𝔤, (∀ z, traceForm K 𝔤 M y z = 0) → y = 0) (h : 𝔤) :
    ∃ a : 𝔤, (∀ b : 𝔤, ⁅a, ⁅a, b⁆⁆ = 0 → ⁅a, b⁆ = 0) ∧ ∀ b : 𝔤, ⁅a, b⁆ = 0 → (∃ k : ℕ, (LieAlgebra.ad K 𝔤 h ^ k) b = 0) ∧
      ∀ b' : 𝔤, ⁅a, b'⁆ = 0 → ⁅b, b'⁆ = 0 := by
  obtain ⟨_, ⟨x, le, rfl⟩, exi_136⟩ := (wellFounded_lt (α := Submodule K 𝔤)).has_min
    {V | ∃ x, engel K x ≤ engel K h ∧ V = (engel K x).toSubmodule} ⟨_, h, le_rfl, rfl⟩
  haveI : Infinite K := Infinite.of_injective _ (Nat.cast_injective (R := K))
  haveI : LieRing.IsNilpotent (engel K x) := isNilpotent_of_forall_le_engel _ fun y hy =>
    engel_isBot_of_isMin (Cardinal.natCast_lt_aleph0.le.trans (Cardinal.aleph0_le_mk K)) (engel K x)
      ⟨engel K x, x, self_mem_engel _ _, rfl⟩ le_rfl (by
        rintro ⟨_, z, h_loc_8439, rfl⟩ hz
        have hz' : engel K z ≤ engel K x := hz
        have : (engel K z).toSubmodule = (engel K x).toSubmodule :=
          eq_of_le_of_not_lt hz' (exi_136 _ ⟨z, hz'.trans le, rfl⟩)
        exact (LieSubalgebra.toSubmodule_injective this).ge) ⟨engel K y, y, hy, rfl⟩
  have exists_uniform_adjoint_residual_bound : ∀ (k : ℕ) y z, (LieAlgebra.ad K 𝔤 x ^ k) y = 0 → traceForm K 𝔤 M y ((LieAlgebra.ad K 𝔤 x ^ k) z) = 0 := fun k => by
    induction k with
    | zero => intro y z e; rw [show y = 0 from e]; simp
    | succ k ih =>
      intro y z e
      rw [pow_succ', End.mul_apply, LieAlgebra.ad_apply, ← neg_eq_zero, ← traceForm_apply_lie_apply']
      exact ih _ _ (by rwa [pow_succ] at e)
  haveI : IsLieAbelian (engel K x) := isLieAbelian_of_ker_traceForm_eq_bot K (engel K x) M (eq_bot_iff.2 fun y hy =>
    Subtype.ext (nd y.1 fun z => by
      obtain ⟨k, hk⟩ := (mem_engel_iff _ _ _).1 y.2
      obtain ⟨j, c, le⟩ := ((LieAlgebra.ad K 𝔤 x).eventually_codisjoint_ker_pow_range_pow.and (Filter.eventually_ge_atTop k)).exists
      obtain ⟨p, mp, _, ⟨q, rfl⟩, rfl⟩ := Submodule.mem_sup.1 (c.top_le (Submodule.mem_top (x := z)))
      rw [map_add, exists_uniform_adjoint_residual_bound j _ _ (End.pow_map_zero_of_le le hk), add_zero]
      exact LinearMap.congr_fun hy ⟨p, (mem_engel_iff _ _ _).2 ⟨j, mp⟩⟩))
  have k : ∀ b : 𝔤, ⁅x, b⁆ = 0 → b ∈ engel K x := fun b e => (mem_engel_iff _ _ _).2 ⟨1, by simpa using e⟩
  exact ⟨x, fun b e => congrArg Subtype.val (trivial_lie_zero (engel K x) (engel K x) ⟨x, self_mem_engel _ _⟩
    ⟨b, (mem_engel_iff _ _ _).2 ⟨2, by simpa [pow_two] using e⟩⟩), fun b e =>
    ⟨(mem_engel_iff _ _ _).1 (le (k b e)), fun b' e' =>
      congrArg Subtype.val (trivial_lie_zero (engel K x) (engel K x) ⟨b, k b e⟩ ⟨b', k b' e'⟩)⟩⟩

theorem ad_square_zero_iff_ad_zero {V : polynomial_base n K} (s : Lie.Sub L V) (nd : ∀ y ∈ V, (∀ z ∈ V, y ⬝ᵥ scaled_mul_mem_filtration L K *ᵥ z = 0) → y = 0) {h : complex_coordinate_condition n K} (m : h ∈ V) :
    ∃ a ∈ V, ∀ b ∈ V, (ad L K a *ᵥ ad L K a *ᵥ b = 0 → ad L K a *ᵥ b = 0) ∧ (ad L K a *ᵥ b = 0 → (∃ k : ℕ, ad L K h ^ k *ᵥ b = 0) ∧
      ∀ b' ∈ V, ad L K a *ᵥ b' = 0 → ad L K b *ᵥ b' = 0) := by
  letI := LT.mul_mem_both L K; letI := LT.la L K
  let A : LieSubalgebra K (complex_coordinate_condition n K) := ⟨V, fun a b => s _ a _ b⟩
  obtain ⟨a, k, k'⟩ := trace_form_nondegenerate_consequence (K := K) (𝔤 := A) (M := complex_coordinate_condition n K)
    (fun y e => Subtype.ext (nd y.1 y.2 fun z a => (LT.lie_coordinate_identity L K y.1 z).symm.trans (e ⟨z, a⟩))) ⟨h, m⟩
  have e : ∀ (j : ℕ) (b : A), ((LieAlgebra.ad K A ⟨h, m⟩ ^ j) b).1 = ad L K h ^ j *ᵥ b.1 := fun j b => by
    induction j with
    | zero => simp
    | succ j ih => rw [pow_succ', pow_succ', ← mulVec_mulVec, ← ih]; rfl
  exact ⟨a.1, a.2, fun b combine_algebra_blocks => ⟨fun z => congrArg Subtype.val (k ⟨b, combine_algebra_blocks⟩ (Subtype.ext z)), fun z =>
    ⟨(k' ⟨b, combine_algebra_blocks⟩ (Subtype.ext z)).1.imp fun j hj => (e j ⟨b, combine_algebra_blocks⟩).symm.trans (congrArg Subtype.val hj),
      fun b' mb' z' => congrArg Subtype.val ((k' ⟨b, combine_algebra_blocks⟩ (Subtype.ext z)).2 ⟨b', mb'⟩ (Subtype.ext z'))⟩⟩⟩

end finite_scale_index.integral_polynomial_hypothesis.A
