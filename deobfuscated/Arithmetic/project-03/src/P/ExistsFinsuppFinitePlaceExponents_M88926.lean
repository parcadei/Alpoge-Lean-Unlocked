module

public import P.WeightedNormMulLe_M75310

@[expose] public section

noncomputable section
namespace Corollaries_1.Curves_1
namespace field_of_definition_condition_1

open Polynomial IntermediateFieldAdjoin_2 FinitePolynomialIdentities IntermediateFieldRoots PolynomialFinset PolynomialFinsupp

variable {k K : Type} [Field k] [Field K] [Algebra k K] {𝓑 : Med_100 k K} {ι : Type} [DecidableEq ι]
  {P : DerivationEmbeddingFamily 𝓑.D (𝓑.sta_100 ⊕ ι)} (Y : GermEmbedding P) (p : 𝓑.sta_100 ⊕ ι)

abbrev point_subalgebra_2 : Subalgebra P.L Y.E := localRing_1 Y (coordinate_relation_ideal Y p) (point_ideal_is_maximal Y p).isPrime

theorem constant_coeff_ne_zero_of_not_mem_ideal {s : generated_field_subalgebra Y} (hs : s ∉ coordinate_relation_ideal Y p) :
    PowerSeries.constantCoeff (exists_eval_sub_eq_sum Y p s) ≠ 0 := by
  rw [series_constant_coeff_eq_value]
  exact fun h => hs ((mem_ideal_iff_value_eq_zero Y).2 h)

def exists_common_polynomial_denominator (f : point_subalgebra_2 Y p) : generated_field_subalgebra Y := Classical.choose f.2

theorem common_denominator_not_mem_ideal (f : point_subalgebra_2 Y p) : exists_common_polynomial_denominator Y p f ∉ coordinate_relation_ideal Y p := (Classical.choose_spec f.2).1

theorem denominator_mul_mem_subalgebra (f : point_subalgebra_2 Y p) : (exists_common_polynomial_denominator Y p f : Y.E) * f ∈ generated_field_subalgebra Y := (Classical.choose_spec f.2).2

def specializes_to_endomorphism_polynomial (f : point_subalgebra_2 Y p) : PowerSeries P.L :=
  exists_eval_sub_eq_sum Y p ⟨_, denominator_mul_mem_subalgebra Y p f⟩ * (exists_eval_sub_eq_sum Y p (exists_common_polynomial_denominator Y p f))⁻¹

theorem point_evaluation_identity (f : point_subalgebra_2 Y p) {s : generated_field_subalgebra Y}
    (finite_place_sum_of_projective_image : (s : Y.E) * f ∈ generated_field_subalgebra Y) : specializes_to_endomorphism_polynomial Y p f * exists_eval_sub_eq_sum Y p s = exists_eval_sub_eq_sum Y p ⟨_, finite_place_sum_of_projective_image⟩ := by
  set d := exists_common_polynomial_denominator Y p f
  have hd := constant_coeff_ne_zero_of_not_mem_ideal Y p (common_denominator_not_mem_ideal Y p f)
  have e : (⟨_, denominator_mul_mem_subalgebra Y p f⟩ : generated_field_subalgebra Y) * s = ⟨_, finite_place_sum_of_projective_image⟩ * d := Subtype.ext (by push_cast; ring)
  have e' := congrArg (exists_eval_sub_eq_sum Y p) e
  rw [map_mul, map_mul] at e'
  calc specializes_to_endomorphism_polynomial Y p f * exists_eval_sub_eq_sum Y p s
      = exists_eval_sub_eq_sum Y p ⟨_, denominator_mul_mem_subalgebra Y p f⟩ * exists_eval_sub_eq_sum Y p s * (exists_eval_sub_eq_sum Y p d)⁻¹ := by rw [specializes_to_endomorphism_polynomial]; ring
    _ = exists_eval_sub_eq_sum Y p ⟨_, finite_place_sum_of_projective_image⟩ * (exists_eval_sub_eq_sum Y p d * (exists_eval_sub_eq_sum Y p d)⁻¹) := by rw [e']; ring
    _ = exists_eval_sub_eq_sum Y p ⟨_, finite_place_sum_of_projective_image⟩ := by rw [PowerSeries.mul_inv_cancel _ hd, mul_one]

theorem eval_endomorphism_polynomial_eq_value (f : point_subalgebra_2 Y p) {s : generated_field_subalgebra Y} (hs : s ∉ coordinate_relation_ideal Y p)
    (finite_place_sum_of_projective_image : (s : Y.E) * f ∈ generated_field_subalgebra Y) (z : PowerSeries P.L) (hz : z * exists_eval_sub_eq_sum Y p s = exists_eval_sub_eq_sum Y p ⟨_, finite_place_sum_of_projective_image⟩) :
    specializes_to_endomorphism_polynomial Y p f = z := by
  have hs' := constant_coeff_ne_zero_of_not_mem_ideal Y p hs
  calc specializes_to_endomorphism_polynomial Y p f = specializes_to_endomorphism_polynomial Y p f * exists_eval_sub_eq_sum Y p s * (exists_eval_sub_eq_sum Y p s)⁻¹ := by
        rw [mul_assoc, PowerSeries.mul_inv_cancel _ hs', mul_one]
    _ = z := by rw [point_evaluation_identity Y p f finite_place_sum_of_projective_image, ← hz, mul_assoc, PowerSeries.mul_inv_cancel _ hs', mul_one]

theorem one_not_mem_prime : (1 : generated_field_subalgebra Y) ∉ coordinate_relation_ideal Y p := by
  rw [mem_ideal_iff_value_eq_zero, map_one]; exact one_ne_zero

theorem point_morphism_algebra_map (c : P.L) : specializes_to_endomorphism_polynomial Y p (algebraMap P.L (point_subalgebra_2 Y p) c) = algebraMap P.L _ c := by
  have finite_place_sum_of_projective_image : ((1 : generated_field_subalgebra Y) : Y.E) * (algebraMap P.L (point_subalgebra_2 Y p) c : Y.E) ∈ generated_field_subalgebra Y := by
    rw [OneMemClass.coe_one, one_mul]; exact (generated_field_subalgebra Y).algebraMap_mem c
  refine eval_endomorphism_polynomial_eq_value Y p _ (one_not_mem_prime Y p) finite_place_sum_of_projective_image _ ?_
  rw [map_one, mul_one, ← AlgHom.commutes (exists_eval_sub_eq_sum Y p) c]
  congr 1
  refine Subtype.ext ?_
  change _ = ((1 : generated_field_subalgebra Y) : Y.E) * ((algebraMap P.L (point_subalgebra_2 Y p) c : point_subalgebra_2 Y p) : Y.E)
  rw [OneMemClass.coe_one, one_mul]
  rfl

theorem denominator_mul_not_mem_ideal (f g : point_subalgebra_2 Y p) : exists_common_polynomial_denominator Y p f * exists_common_polynomial_denominator Y p g ∉ coordinate_relation_ideal Y p :=
  (point_ideal_is_maximal Y p).isPrime.mul_notMem (common_denominator_not_mem_ideal Y p f) (common_denominator_not_mem_ideal Y p g)

def point_series_hom : point_subalgebra_2 Y p →ₐ[P.L] PowerSeries P.L where
  toFun := specializes_to_endomorphism_polynomial Y p
  map_one' := by simpa using point_morphism_algebra_map Y p 1
  map_mul' f g := by
    have hm : ((exists_common_polynomial_denominator Y p f * exists_common_polynomial_denominator Y p g : generated_field_subalgebra Y) : Y.E) * ((f * g : point_subalgebra_2 Y p) : Y.E) =
        ((exists_common_polynomial_denominator Y p f : Y.E) * f) * ((exists_common_polynomial_denominator Y p g : Y.E) * g) := by push_cast; ring
    refine eval_endomorphism_polynomial_eq_value Y p (f * g) (denominator_mul_not_mem_ideal Y p f g) (hm ▸ mul_mem (denominator_mul_mem_subalgebra Y p f)
      (denominator_mul_mem_subalgebra Y p g)) _ ?_
    rw [map_mul, show specializes_to_endomorphism_polynomial Y p f * specializes_to_endomorphism_polynomial Y p g * (exists_eval_sub_eq_sum Y p (exists_common_polynomial_denominator Y p f) * exists_eval_sub_eq_sum Y p (exists_common_polynomial_denominator Y p g)) =
      (specializes_to_endomorphism_polynomial Y p f * exists_eval_sub_eq_sum Y p (exists_common_polynomial_denominator Y p f)) * (specializes_to_endomorphism_polynomial Y p g * exists_eval_sub_eq_sum Y p (exists_common_polynomial_denominator Y p g)) by ring,
      point_evaluation_identity Y p f (denominator_mul_mem_subalgebra Y p f),
      point_evaluation_identity Y p g (denominator_mul_mem_subalgebra Y p g), ← map_mul]
    congr 1
    exact Subtype.ext (by simp only [MulMemClass.coe_mul]; exact hm.symm)
  map_zero' := by simpa using point_morphism_algebra_map Y p 0
  map_add' f g := by
    have hm : ((exists_common_polynomial_denominator Y p f * exists_common_polynomial_denominator Y p g : generated_field_subalgebra Y) : Y.E) * ((f + g : point_subalgebra_2 Y p) : Y.E) =
        (exists_common_polynomial_denominator Y p g : Y.E) * ((exists_common_polynomial_denominator Y p f : Y.E) * f) + (exists_common_polynomial_denominator Y p f : Y.E) * ((exists_common_polynomial_denominator Y p g : Y.E) * g) := by
      push_cast; ring
    have hmem : (exists_common_polynomial_denominator Y p g : Y.E) * ((exists_common_polynomial_denominator Y p f : Y.E) * f) + (exists_common_polynomial_denominator Y p f : Y.E) * ((exists_common_polynomial_denominator Y p g : Y.E) * g)
        ∈ generated_field_subalgebra Y :=
      add_mem (mul_mem (exists_common_polynomial_denominator Y p g).2 (denominator_mul_mem_subalgebra Y p f)) (mul_mem (exists_common_polynomial_denominator Y p f).2 (denominator_mul_mem_subalgebra Y p g))
    refine eval_endomorphism_polynomial_eq_value Y p (f + g) (denominator_mul_not_mem_ideal Y p f g) (hm ▸ hmem) _ ?_
    rw [map_mul, add_mul, show specializes_to_endomorphism_polynomial Y p f * (exists_eval_sub_eq_sum Y p (exists_common_polynomial_denominator Y p f) * exists_eval_sub_eq_sum Y p (exists_common_polynomial_denominator Y p g)) =
      (specializes_to_endomorphism_polynomial Y p f * exists_eval_sub_eq_sum Y p (exists_common_polynomial_denominator Y p f)) * exists_eval_sub_eq_sum Y p (exists_common_polynomial_denominator Y p g) by ring,
      show specializes_to_endomorphism_polynomial Y p g * (exists_eval_sub_eq_sum Y p (exists_common_polynomial_denominator Y p f) * exists_eval_sub_eq_sum Y p (exists_common_polynomial_denominator Y p g)) =
      (specializes_to_endomorphism_polynomial Y p g * exists_eval_sub_eq_sum Y p (exists_common_polynomial_denominator Y p g)) * exists_eval_sub_eq_sum Y p (exists_common_polynomial_denominator Y p f) by ring,
      point_evaluation_identity Y p f (denominator_mul_mem_subalgebra Y p f),
      point_evaluation_identity Y p g (denominator_mul_mem_subalgebra Y p g), ← map_mul, ← map_mul, ← map_add]
    congr 1
    exact Subtype.ext (by simp only [MulMemClass.coe_mul, AddMemClass.coe_add]; ring)
  commutes' c := point_morphism_algebra_map Y p c

theorem local_expansion_eq_ring_expansion {f : Y.E} (hf : f ∈ generated_field_subalgebra Y) :
    specializes_to_endomorphism_polynomial Y p ⟨f, mem_local_ring_of_mem_ring Y _ hf⟩ = exists_eval_sub_eq_sum Y p ⟨f, hf⟩ := by
  have finite_place_sum_of_projective_image : ((1 : generated_field_subalgebra Y) : Y.E) * f ∈ generated_field_subalgebra Y := by rw [OneMemClass.coe_one, one_mul]; exact hf
  refine eval_endomorphism_polynomial_eq_value Y p _ (one_not_mem_prime Y p) finite_place_sum_of_projective_image _ ?_
  rw [map_one, mul_one]
  congr 1
  exact Subtype.ext (by change f = ((1 : generated_field_subalgebra Y) : Y.E) * f; rw [OneMemClass.coe_one, one_mul])

theorem point_series_parameter : specializes_to_endomorphism_polynomial Y p ⟨_, mem_local_ring_of_mem_ring Y _ (coord_mem_local_ring Y p)⟩ = PowerSeries.X := by
  rw [local_expansion_eq_ring_expansion Y p (coord_mem_local_ring Y p)]
  have e : (⟨Y.exists_bounded_homogeneous_reduction p, coord_mem_local_ring Y p⟩ : generated_field_subalgebra Y) = ⟨_, aeval_mem_of_integral_coeffs Y (X - C (P.x p 𝓑.t))⟩ :=
    Subtype.ext (reduction_eq_aeval_sub Y p)
  rw [e, FinitePolynomialIdentities.exists_eval_sub_eq_sum, affine_point_eval_aeval, RationalPolynomial.taylor_parameter_eq_const_add_x 𝓑.D (P.x p) 𝓑.derivation_eq]
  simp

theorem point_series_basis_coeff (l : Fin (𝓑.m + 1)) (n : ℕ) :
    PowerSeries.coeff n (specializes_to_endomorphism_polynomial Y p ⟨_, mem_local_ring_of_mem_ring Y _ (period_image_mem_generated_subalgebra Y l)⟩) =
      ((n.factorial : ℚ)⁻¹) • P.x p (𝓑.D^[n] (𝓑.ω l)) := by
  rw [local_expansion_eq_ring_expansion Y p (period_image_mem_generated_subalgebra Y l), FinitePolynomialIdentities.exists_eval_sub_eq_sum, affine_eval_generator, RationalPolynomial.taylor_map_apply, RationalPolynomial.coeff_taylor_series]

theorem coordinate_not_mem_point_ideal : (⟨_, point_factor_mem_generated_subalgebra Y p⟩ : generated_field_subalgebra Y) ∉ coordinate_relation_ideal Y p := by
  rw [mem_ideal_iff_value_eq_zero, local_value_eq_one]; exact one_ne_zero

theorem quotient_mem_point_subalgebra (f : point_subalgebra_2 Y p) (h : PowerSeries.constantCoeff (specializes_to_endomorphism_polynomial Y p f) = 0) :
    (f : Y.E) / Y.exists_bounded_homogeneous_reduction p ∈ point_subalgebra_2 Y p := by
  have hn : value_1 Y p ⟨_, denominator_mul_mem_subalgebra Y p f⟩ = 0 := by
    have := congrArg PowerSeries.constantCoeff (point_evaluation_identity Y p f (denominator_mul_mem_subalgebra Y p f))
    rw [map_mul, h, zero_mul, series_constant_coeff_eq_value] at this
    exact this.symm
  obtain ⟨c, hc, hce⟩ := exists_point_factor_remainder Y p ⟨_, denominator_mul_mem_subalgebra Y p f⟩
  rw [hn, map_zero, zero_mul, sub_zero] at hce
  have h_loc_12517 : (exists_common_polynomial_denominator Y p f : Y.E) * f * point_factor Y p = Y.exists_bounded_homogeneous_reduction p * c := hce
  have hs : exists_common_polynomial_denominator Y p f * ⟨point_factor Y p, point_factor_mem_generated_subalgebra Y p⟩ ∉ coordinate_relation_ideal Y p :=
    (point_ideal_is_maximal Y p).isPrime.mul_notMem (common_denominator_not_mem_ideal Y p f) (coordinate_not_mem_point_ideal Y p)
  have hm : (exists_common_polynomial_denominator Y p f : Y.E) * point_factor Y p * (f / Y.exists_bounded_homogeneous_reduction p) ∈ generated_field_subalgebra Y := by
    rw [show (exists_common_polynomial_denominator Y p f : Y.E) * point_factor Y p * (f / Y.exists_bounded_homogeneous_reduction p) =
      (exists_common_polynomial_denominator Y p f : Y.E) * f * point_factor Y p / Y.exists_bounded_homogeneous_reduction p by ring, h_loc_12517, mul_div_cancel_left₀ _ (homogeneous_reduction_ne_zero Y p)]
    exact hc
  exact ⟨_, hs, hm⟩

theorem kernel_sub_inverse_mem_point_subalgebra : Y.kernel p - (Y.exists_bounded_homogeneous_reduction p)⁻¹ ∈ point_subalgebra_2 Y p := by
  obtain ⟨c, hc, hce⟩ := exists_point_factor_remainder Y p ⟨_, point_factor_mem_generated_subalgebra Y p⟩
  rw [local_value_eq_one, map_one, one_mul] at hce
  refine ⟨⟨_, point_factor_mem_generated_subalgebra Y p⟩, coordinate_not_mem_point_ideal Y p, ?_⟩
  change point_factor Y p * (Y.kernel p - (Y.exists_bounded_homogeneous_reduction p)⁻¹) ∈ generated_field_subalgebra Y
  rw [log_scale_ceiling_sq, show point_factor Y p * (point_factor Y p / Y.exists_bounded_homogeneous_reduction p - (Y.exists_bounded_homogeneous_reduction p)⁻¹) =
    (point_factor Y p * point_factor Y p - point_factor Y p) / Y.exists_bounded_homogeneous_reduction p by ring, hce, mul_div_cancel_left₀ _ (homogeneous_reduction_ne_zero Y p)]
  exact hc

theorem kernel_regular_away_from_point {𝔪 : Ideal (generated_field_subalgebra Y)} (h_ne_224 : 𝔪.IsMaximal) (eva_108 : 𝔪 ≠ coordinate_relation_ideal Y p) :
    Y.kernel p ∈ localRing_1 Y 𝔪 h_ne_224.isPrime := by
  obtain ⟨b, hb, dedekind_bound_of_eliminant⟩ := SetLike.not_le_iff_exists.1 fun hle =>
    eva_108 ((point_ideal_is_maximal Y p).eq_of_le h_ne_224.ne_top hle).symm
  obtain ⟨c, hc, hce⟩ := exists_point_factor_remainder Y p b
  rw [(mem_ideal_iff_value_eq_zero Y).1 hb, map_zero, zero_mul, sub_zero] at hce
  refine ⟨b, dedekind_bound_of_eliminant, ?_⟩
  rw [log_scale_ceiling_sq, mul_div_assoc', hce, mul_div_cancel_left₀ _ (homogeneous_reduction_ne_zero Y p)]
  exact hc

theorem inverse_parameter_regular_at_other_point {p' : 𝓑.sta_100 ⊕ ι} (h : p ≠ p') : (Y.exists_bounded_homogeneous_reduction p')⁻¹ ∈ point_subalgebra_2 Y p := by
  refine ⟨⟨_, coord_mem_local_ring Y p'⟩, ?_, ?_⟩
  · rw [mem_ideal_iff_value_eq_zero, value_coordinate_difference]
    exact sub_ne_zero.2 (parameter_ne_of_index_ne h)
  · change Y.exists_bounded_homogeneous_reduction p' * (Y.exists_bounded_homogeneous_reduction p')⁻¹ ∈ generated_field_subalgebra Y
    rw [mul_inv_cancel₀ (homogeneous_reduction_ne_zero Y p')]
    exact one_mem _

theorem generated_algebra_le_point_algebra {f : Y.E} (hf : f ∈ generated_field_subalgebra Y) : f ∈ point_subalgebra_2 Y p :=
  mem_local_ring_of_mem_ring Y _ hf

def exists_finsupp_finite_place_exponents : MarkedSubalgebraFamily Y where
  Λ := Option {𝔪 : Ideal (generated_field_subalgebra Y) // 𝔪.IsMaximal}
  O v := v.elim (point_subalgebra Y) fun 𝔪 => localRing_1 Y 𝔪.1 𝔪.2.isPrime
  pt := ⟨fun p => some ⟨coordinate_relation_ideal Y p, point_ideal_is_maximal Y p⟩, fun p q h =>
    ideal_map_injective_1 Y (congrArg Subtype.val (Option.some_injective _ h))⟩
  inf := none
  coordinate_map_ne_zero _ := Option.some_ne_none _
  const f hf := by
    have hB := mem_subalgebra_of_mem_all_local_rings Y fun 𝔪 h_ne_224 => hf (some ⟨𝔪, h_ne_224⟩)
    exact exists_scalar_of_kernel_sum_mem Y 0 hB (by simpa using hf none)
  der_100 j v f hf := by
    cases v with
    | none => exact partial_mem_coordinate_space Y j hf
    | some 𝔪 => exact pd_mem_local_ring Y j 𝔪.2.isPrime hf
  adjoin_mem p v wed_100 hinf := by
    cases v with
    | none => exact absurd rfl hinf
    | some 𝔪 => exact kernel_regular_away_from_point Y p 𝔪.2 fun h => wed_100 (by congr 1; exact Subtype.ext h)
  kernel_sub_inv_mem p := kernel_sub_inverse_mem_point_subalgebra Y p
  sum_mem_iff_reduction_eq_zero r := sum_bounded_reduction_eq_zero Y r
  inf_split r h hh hsum :=
    exists_scalar_of_kernel_sum_mem Y r (mem_subalgebra_of_mem_all_local_rings Y fun 𝔪 h_ne_224 => hh (some ⟨𝔪, h_ne_224⟩) (Option.some_ne_none _)) hsum
  exists_etale_chart_auxiliary p := point_series_hom Y p
  homogeneous_reduction_ne_zero_1 p := homogeneous_reduction_ne_zero Y p
  coord_mem_local_ring p := generated_algebra_le_point_algebra Y p (coord_mem_local_ring Y p)
  inv_mem _ _ h := inverse_parameter_regular_at_other_point Y _ h
  lagrange_basis_coeff_mem p l := generated_algebra_le_point_algebra Y p (period_image_mem_generated_subalgebra Y l)
  prime_series_eq_x p := point_series_parameter Y p
  power_series_coeff_eq p l n := point_series_basis_coeff Y p l n
  div_mem p f hf := quotient_mem_point_subalgebra Y p f hf

end field_of_definition_condition_1

theorem field_of_definition_condition_holds : field_of_definition_condition_1 := fun _ _ _ _ _ _ _ _ _ _ Y => ⟨field_of_definition_condition_1.exists_finsupp_finite_place_exponents Y⟩

end Corollaries_1.Curves_1
