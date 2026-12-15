import P.TracePowerSpecialization_M76001

noncomputable section
namespace w_arith.UniformTestBounds.ValuedExtension_2
open has_bounded_polynomial_representation.V IsLocalRing Polynomial IntermediateField Module

theorem det_mem_subring_2 {ι R : Type} [Fintype ι] [DecidableEq ι] [CommRing R] (S : Subring R) (M : Matrix ι ι R)
    (hM : ∀ i j, M i j ∈ S) : M.det ∈ S := by
  rw [Matrix.det_apply]
  exact sum_mem fun σ _ => by rw [Units.smul_def]; exact zsmul_mem (prod_mem fun i _ => hM _ _) _

variable {K L : Type} [Field K] [Field L] [Algebra K L] {W : ValuationSubring K} {f : L}
  {ι : Type} [Fintype ι] [DecidableEq ι]

theorem trace_dual_basis_mul (β : Basis ι K⟮f⟯ L) (hB : (Algebra.traceForm K⟮f⟯ L).Nondegenerate) (a : ι) (w : L) :
    Algebra.trace K⟮f⟯ L ((Algebra.traceForm K⟮f⟯ L).dualBasis hB β a * w) = β.repr w a := by
  conv_lhs => rw [← β.sum_repr w]
  rw [Finset.mul_sum, map_sum]
  simp_rw [mul_smul_comm, LinearMap.map_smul, ← Algebra.traceForm_apply, LinearMap.BilinForm.apply_dualBasis_left]
  simp

variable [IsAlgClosed K] [CharZero K] [Mie_100 K L] (h : UniformClosureHypotheses) (hW : ∀ q : ℚ, (q : K) ∈ W)
include h hW

theorem trace_dual_coordinate_control (hf : Transcendental K f) (β : Basis ι K⟮f⟯ L) (β' : ι → L)
    (h_loc_16134 : ∀ a w, Algebra.trace K⟮f⟯ L (β' a * w) = β.repr w a)
    (co_mul_vec_eq_map_of_real_mul_vec : ∀ x, (∀ V ∈ exists_bounded_irreducible_cover W f, x ∈ V.V) → ∀ a, ∀ V ∈ exists_bounded_irreducible_cover W f, (β.repr x a : L) ∈ V.V)
    (a : ι) :
    ∀ V ∈ exists_bounded_irreducible_cover W f, β' a ∈ V.V := by
  classical
  have cl := h.closure K L W hW f hf
  by_contra hc
  push_neg at hc
  obtain ⟨half_support_integral, hV1, hy1⟩ := hc
  have frame_residual : β' a ≠ 0 := fun e => hy1 (e ▸ half_support_integral.V.zero_mem)
  obtain ⟨t, t0, ht, vanish_of_mul_vec_eq_zero, hV0, h1⟩ := eval_weighted_homogeneous_scale h hW cl.1 cl.2.1 frame_residual
  have tendsto_coeff_sum_smul : W.valuation t⁻¹ < 1 := by
    refine (valuation_lt_one_iff_mem_1 W (inv_ne_zero t0)).2 ?_
    rw [inv_inv]; intro exists_ring_maps_with_nilpotent_images; apply hy1
    have := half_support_integral.V.mul_mem _ _ (ht half_support_integral hV1) ((algebra_map_mem_of_abs_le_one half_support_integral t).2 exists_ring_maps_with_nilpotent_images)
    rwa [div_mul_cancel₀ _ ((_root_.map_ne_zero (algebraMap K L)).2 t0)] at this
  obtain ⟨p, hp1, h_mem_2162⟩ := cl.2.2.2.2.2.2.1 (β' a / algebraMap K L t) ht
  set y' := aeval f p * (β' a / algebraMap K L t) with h_arg_1939
  have h_loc_18360 : vanish_of_mul_vec_eq_zero.V.valuation y' = 1 := by rw [h_arg_1939, Valuation.map_mul, hp1 vanish_of_mul_vec_eq_zero hV0, h1, one_mul]
  refine (valuation_lt_one_on_cover h hW hf y' h_mem_2162 ?_ vanish_of_mul_vec_eq_zero hV0).ne h_loc_18360
  intro b hb q n hq
  obtain ⟨q', hq', h_loc_2066⟩ := cl.2.2.2.2.2.1 _ (mul_mem h_mem_2162 hb)
  have qq : q = q' :=
    (transcendental_iff_injective.1 hf) ((trace_power_specialization h hW hf hq).symm.trans (trace_power_specialization h hW hf hq'))
  subst qq
  refine (valuation_eval_lt_one_iff h hW hf hV0 h_loc_2066).1 ?_ n
  rw [← trace_power_specialization h hW hf hq]
  have e0 : y' * b = (aeval (AdjoinSimple.gen K f) p * algebraMap K K⟮f⟯ t⁻¹) • (β' a * b) := by
    rw [Algebra.smul_def, IntermediateField.algebraMap_apply, IntermediateField.coe_mul,
      AdjoinSimple.coe_aeval_gen_apply, IntermediateField.coe_algebraMap_apply, h_arg_1939, map_inv₀]
    ring
  rw [e0, LinearMap.map_smul, h_loc_16134, smul_eq_mul, IntermediateField.coe_mul, IntermediateField.coe_mul,
    AdjoinSimple.coe_aeval_gen_apply, IntermediateField.coe_algebraMap_apply, mul_comm (aeval f p), mul_assoc]
  exact valuation_mul_lt_one_of_mem_2 vanish_of_mul_vec_eq_zero.V ((valuation_lt_one_transfer vanish_of_mul_vec_eq_zero _).2 tendsto_coeff_sum_smul) (vanish_of_mul_vec_eq_zero.V.mul_mem _ _
    ((vanish_of_mul_vec_eq_zero.V.valuation_le_one_iff _).1 (hp1 vanish_of_mul_vec_eq_zero hV0).le) (co_mul_vec_eq_map_of_real_mul_vec b (mem_cover_of_approximation h hW hf hb) a vanish_of_mul_vec_eq_zero hV0))

theorem valuation_bound_of_integral_coordinates_1 (hf : Transcendental K f) (β : Basis ι K⟮f⟯ L) (h_le_3501 : ∀ a, β a ∈ preserves_product_and_polynomial_of_approx W.toSubring f)
    (co_mul_vec_eq_map_of_real_mul_vec : ∀ x, (∀ V ∈ exists_bounded_irreducible_cover W f, x ∈ V.V) → ∀ a, ∀ V ∈ exists_bounded_irreducible_cover W f, (β.repr x a : L) ∈ V.V) :
    ∀ V ∈ exists_bounded_irreducible_cover W f,
      V.V.valuation ((Matrix.of fun a c => Algebra.trace K⟮f⟯ L (β a * β c)).det : L) = 1 := by
  classical
  haveI : FiniteDimensional K⟮f⟯ L := finite_dimensional_adjoin_transcendental hf
  have hB := traceForm_nondegenerate K⟮f⟯ L
  obtain ⟨β', h_loc_16134⟩ : ∃ β' : ι → L, ∀ a w, Algebra.trace K⟮f⟯ L (β' a * w) = β.repr w a :=
    ⟨_, trace_dual_basis_mul β hB⟩
  have cross_ratio_sequence_bound : (Matrix.of fun a c => Algebra.trace K⟮f⟯ L (β a * β c)) *
      (Matrix.of fun a c => Algebra.trace K⟮f⟯ L (β' a * β' c)) = 1 := by
    refine Matrix.ext fun a c => ?_
    rw [Matrix.mul_apply, Matrix.one_apply]
    simp only [Matrix.of_apply]
    have spe_100 : β' c = ∑ b, Algebra.trace K⟮f⟯ L (β' b * β' c) • β b := by
      simp_rw [h_loc_16134]; exact (β.sum_repr (β' c)).symm
    calc ∑ b, Algebra.trace K⟮f⟯ L (β a * β b) * Algebra.trace K⟮f⟯ L (β' b * β' c) =
        Algebra.trace K⟮f⟯ L (β a * β' c) := by
          conv_rhs => rw [spe_100]
          rw [Finset.mul_sum, map_sum]
          refine Finset.sum_congr rfl fun b _ => ?_
          rw [mul_smul_comm, LinearMap.map_smul, smul_eq_mul, mul_comm]
      _ = if a = c then 1 else 0 := by rw [mul_comm, h_loc_16134, β.repr_self, Finsupp.single_apply]
  intro V hV
  have double_variable_polynomial : ∀ a, β' a ∈ V.V := fun a => trace_dual_coordinate_control h hW hf β β' h_loc_16134 co_mul_vec_eq_map_of_real_mul_vec a V hV
  have bV : ∀ a, β a ∈ V.V := fun a => mem_cover_of_approximation h hW hf (h_le_3501 a) V hV
  have mem : ∀ y : ι → L, (∀ a, ∀ V ∈ exists_bounded_irreducible_cover W f, y a ∈ V.V) →
      (((Matrix.of fun a c => Algebra.trace K⟮f⟯ L (y a * y c)).det : K⟮f⟯) : L) ∈ V.V := by
    intro y hy
    rw [← IntermediateField.algebraMap_apply, RingHom.map_det]
    exact det_mem_subring_2 V.V.toSubring _ fun a c => witt_character_coeff_bound h hW hf
      (fun V' hV' => V'.V.mul_mem _ _ (hy a V' hV') (hy c V' hV')) hV
  have h1 := congrArg (fun x : K⟮f⟯ => V.V.valuation (x : L)) (congrArg Matrix.det cross_ratio_sequence_bound)
  simp only [Matrix.det_mul, Matrix.det_one, IntermediateField.coe_mul, IntermediateField.coe_one,
    Valuation.map_mul, Valuation.map_one] at h1
  have mG := mem β fun a V' hV' => mem_cover_of_approximation h hW hf (h_le_3501 a) V' hV'
  have mem_iff_mul_vec_eq := mem β' fun a V' hV' => trace_dual_coordinate_control h hW hf β β' h_loc_16134 co_mul_vec_eq_map_of_real_mul_vec a V' hV'
  refine le_antisymm ((V.V.valuation_le_one_iff _).2 mG) ?_
  calc (1 : _) = _ := h1.symm
    _ ≤ _ := mul_le_of_le_one_right' ((V.V.valuation_le_one_iff _).2 mem_iff_mul_vec_eq)

end w_arith.UniformTestBounds.ValuedExtension_2
