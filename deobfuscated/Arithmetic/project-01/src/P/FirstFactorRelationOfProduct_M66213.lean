import P.DerivationEmbeddingInvariance_M42459
import P.LocalizedIndicatorWeightSubEq_M09232
set_option autoImplicit false

noncomputable section
namespace CanonicalHeights_1.P.ContinuousDifferentiability_2
open int_106 DualLieFrames.T ComplexArithmetic.K is_dependent_over_set PlaneCurveParametrizationData finite_place_sum finite_place_sum.ControlledFiberMap Matrix Module

def first_factor_relation_of_product {I J : Type} (x : I → ℂ) (y : J → ℂ) : I × J → ℂ := fun p => x p.1 * y p.2

section
variable {I J : Type}

theorem product_relation_smul_smul (c d : ℂ) (x : I → ℂ) (y : J → ℂ) : first_factor_relation_of_product (c • x) (d • y) = (c * d) • first_factor_relation_of_product x y := by
  funext p
  simp only [first_factor_relation_of_product, Pi.smul_apply, smul_eq_mul]
  ring

theorem first_factor_smul_left (c : ℂ) (x : I → ℂ) (y : J → ℂ) : first_factor_relation_of_product (c • x) y = c • first_factor_relation_of_product x y := by
  funext p
  simp only [first_factor_relation_of_product, Pi.smul_apply, smul_eq_mul]
  ring

theorem first_factor_smul_right (c : ℂ) (x : I → ℂ) (y : J → ℂ) : first_factor_relation_of_product x (c • y) = c • first_factor_relation_of_product x y := by
  funext p
  simp only [first_factor_relation_of_product, Pi.smul_apply, smul_eq_mul]
  ring

theorem product_vector_ne_zero {x : I → ℂ} {y : J → ℂ} (hx : x ≠ 0) (hy : y ≠ 0) : first_factor_relation_of_product x y ≠ 0 := by
  obtain ⟨i, hi⟩ := Function.ne_iff.1 hx
  obtain ⟨j, hj⟩ := Function.ne_iff.1 hy
  exact Function.ne_iff.2 ⟨(i, j), mul_ne_zero hi hj⟩

theorem product_model_ne_zero {x : I → Q} {y : J → Q} (hx : x ≠ 0) (hy : y ≠ 0) : exists_ring_model_of_product_independence x y ≠ 0 := by
  obtain ⟨i, hi⟩ := Function.ne_iff.1 hx
  obtain ⟨j, hj⟩ := Function.ne_iff.1 hy
  exact Function.ne_iff.2 ⟨(i, j), mul_ne_zero hi hj⟩

theorem product_relation_comp_embedding (e : Q →+* ℂ) (a : I → Q) (b : J → Q) : first_factor_relation_of_product (e ∘ a) (e ∘ b) = e ∘ exists_ring_model_of_product_independence a b := by
  funext p
  simp only [first_factor_relation_of_product, exists_ring_model_of_product_independence, Function.comp_apply, map_mul]

theorem differentiable_first_factor_relation [Fintype I] [Fintype J] {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {f : E → I → ℂ} {f' : E → J → ℂ}
    (h : Differentiable ℂ f) (h' : Differentiable ℂ f') : Differentiable ℂ fun z => first_factor_relation_of_product (f z) (f' z) :=
  differentiable_pi.2 fun p => (differentiable_pi.1 h p.1).mul (differentiable_pi.1 h' p.2)

end

theorem mul_exp_eq_of_sum_eq (χ χ' a b c d : ℂ) (h : a + b = c + d) :
    χ * Complex.exp a * (χ' * Complex.exp b) = χ * Complex.exp c * (χ' * Complex.exp d) := by
  have e : Complex.exp a * Complex.exp b = Complex.exp c * Complex.exp d := by
    rw [← Complex.exp_add, ← Complex.exp_add, h]
  linear_combination χ * χ' * e

variable {g : ℕ}

theorem period_pairing_add_left_1 (H : Matrix (Fin g) (Fin g) ℂ) (z w l : Fin g → ℂ) : weighted_product_bound H (z + w) l = weighted_product_bound H z l + weighted_product_bound H w l := by
  simp only [weighted_product_bound, Matrix.mulVec_add, dotProduct_add]

theorem pairing_sub_left (H : Matrix (Fin g) (Fin g) ℂ) (z w l : Fin g → ℂ) : weighted_product_bound H (z - w) l = weighted_product_bound H z l - weighted_product_bound H w l := by
  simp only [weighted_product_bound, Matrix.mulVec_sub, dotProduct_sub]

theorem pairing_neg_left (H : Matrix (Fin g) (Fin g) ℂ) (z l : Fin g → ℂ) : weighted_product_bound H (-z) l = -weighted_product_bound H z l := by
  simp only [weighted_product_bound, Matrix.mulVec_neg, dotProduct_neg]

theorem weighted_product_neg_right (H : Matrix (Fin g) (Fin g) ℂ) (z l : Fin g → ℂ) : weighted_product_bound H z (-l) = -weighted_product_bound H z l := by
  simp only [weighted_product_bound, star_neg, neg_dotProduct]

theorem exists_homogeneous_tensor_poly {ι : Type} [Fintype ι] {Λ : AddSubgroup (Fin g → ℂ)} {X : (Fin g → ℂ) → ι → ℂ}
    (h : ProjectiveLatticeEmbedding (RingHom.id ℂ) Λ X) : Cone Set.univ fun p : (Fin g → ℂ) × (Fin g → ℂ) => first_factor_relation_of_product (X p.1) (X p.2) := by
  have hd : Differentiable ℂ fun p : (Fin g → ℂ) × (Fin g → ℂ) => first_factor_relation_of_product (X p.1) (X p.2) :=
    differentiable_first_factor_relation (h.diff.comp differentiable_fst) (h.diff.comp differentiable_snd)
  refine ⟨isOpen_univ, isPreconnected_univ, ComplexArithmetic.K.analytic_on_nhd_of_differentiable_on_1 isOpen_univ hd.differentiableOn,
    fun p _ => product_vector_ne_zero (h.ne _) (h.ne _), ?_, ?_⟩
  · obtain ⟨C, hC, hc⟩ := h.exists_finite_valuation_cover_2
    refine ⟨C ×ˢ C, hC.prod hC, Set.subset_univ _, fun p _ => ?_⟩
    obtain ⟨z, hz, h1⟩ := hc p.1
    obtain ⟨w, hw, h2⟩ := hc p.2
    obtain ⟨c, e1⟩ := (h.inj _ _).2 h1
    obtain ⟨d, e2⟩ := (h.inj _ _).2 h2
    refine ⟨(z, w), ⟨hz, hw⟩, c * d, ?_⟩
    show first_factor_relation_of_product (X p.1) (X p.2) = (c * d) • first_factor_relation_of_product (X z) (X w)
    rw [e1, e2, product_relation_smul_smul]
  · intro p _ t c hc
    have key : ∀ i j, X p.1 i * fderiv ℂ X p.2 t.2 j + X p.2 j * fderiv ℂ X p.1 t.1 i = c * (X p.1 i * X p.2 j) := by
      intro i j
      have a1 : HasFDerivAt (fun q : (Fin g → ℂ) × (Fin g → ℂ) => X q.1 i)
          (((ContinuousLinearMap.proj i).comp (fderiv ℂ X p.1)).comp (ContinuousLinearMap.fst ℂ _ _)) p :=
        (hasFDerivAt_pi'.1 (h.diff p.1).hasFDerivAt i).comp p hasFDerivAt_fst
      have a2 : HasFDerivAt (fun q : (Fin g → ℂ) × (Fin g → ℂ) => X q.2 j)
          (((ContinuousLinearMap.proj j).comp (fderiv ℂ X p.2)).comp (ContinuousLinearMap.snd ℂ _ _)) p :=
        (hasFDerivAt_pi'.1 (h.diff p.2).hasFDerivAt j).comp p hasFDerivAt_snd
      have a3 := hasFDerivAt_pi'.1 (hd p).hasFDerivAt (i, j)
      have le_one_sub_inv_mul := a3.unique (a1.mul a2)
      have iterate_two_pow_le_ack : fderiv ℂ (fun p : (Fin g → ℂ) × (Fin g → ℂ) => first_factor_relation_of_product (X p.1) (X p.2)) p t (i, j) =
          X p.1 i * fderiv ℂ X p.2 t.2 j + X p.2 j * fderiv ℂ X p.1 t.1 i := DFunLike.congr_fun le_one_sub_inv_mul t
      rw [← iterate_two_pow_le_ack, hc]
      rfl
    obtain ⟨i, hi⟩ := Function.ne_iff.1 (h.ne p.1)
    obtain ⟨j, hj⟩ := Function.ne_iff.1 (h.ne p.2)
    rw [Pi.zero_apply] at hi hj
    refine Prod.ext (h.scalar_eq_zero_of_tangent_relation p.1 t.1 (c - fderiv ℂ X p.2 t.2 j / X p.2 j) ?_)
      (h.scalar_eq_zero_of_tangent_relation p.2 t.2 (c - fderiv ℂ X p.1 t.1 i / X p.1 i) ?_)
    · funext i'
      rw [Pi.smul_apply, smul_eq_mul]
      refine mul_left_cancel₀ hj ?_
      have e := div_mul_cancel₀ (fderiv ℂ X p.2 t.2 j) hj
      linear_combination key i' j + X p.1 i' * e
    · funext j'
      rw [Pi.smul_apply, smul_eq_mul]
      refine mul_left_cancel₀ hi ?_
      have e := div_mul_cancel₀ (fderiv ℂ X p.1 t.1 i) hi
      linear_combination key i j' + X p.2 j' * e

variable {I : Type} [Fintype I] {Λ : AddSubgroup (Fin g → ℂ)} {H : Matrix (Fin g) (Fin g) ℂ} {ϑ : (Fin g → ℂ) → I → ℂ}

theorem theta_product_translate (h : ThetaTransformationLaw Λ H ϑ) {l : Fin g → ℂ} (hl : l ∈ Λ) (z w : Fin g → ℂ) : ∃ c : ℂ,
    first_factor_relation_of_product (ϑ (z + l + w)) (ϑ (z + l - w)) = c • first_factor_relation_of_product (ϑ (z + w)) (ϑ (z - w)) ∧ first_factor_relation_of_product (ϑ (z + l)) (ϑ (z + l)) = c • first_factor_relation_of_product (ϑ z) (ϑ z) := by
  obtain ⟨χ, -, e⟩ := h.eve_101 l hl
  refine ⟨_, ?_, by rw [e, product_relation_smul_smul]⟩
  rw [add_right_comm z l w, add_sub_right_comm z l w, e, e, product_relation_smul_smul]
  congr 1
  refine mul_exp_eq_of_sum_eq _ _ _ _ _ _ ?_
  rw [period_pairing_add_left_1, pairing_sub_left]
  ring

theorem theta_pair_lattice_translation (h : ThetaTransformationLaw Λ H ϑ) {l : Fin g → ℂ} (hl : l ∈ Λ) (z w : Fin g → ℂ) : ∃ c : ℂ,
    first_factor_relation_of_product (ϑ (z + (w + l))) (ϑ (z - (w + l))) = c • first_factor_relation_of_product (ϑ (z + w)) (ϑ (z - w)) ∧
      first_factor_relation_of_product (ϑ (w + l)) (ϑ (-(w + l))) = c • first_factor_relation_of_product (ϑ w) (ϑ (-w)) := by
  obtain ⟨χ, -, e⟩ := h.eve_101 l hl
  obtain ⟨χ', -, e'⟩ := h.eve_101 (-l) (neg_mem hl)
  refine ⟨_, ?_, by rw [neg_add, e, e', product_relation_smul_smul]⟩
  rw [← add_assoc, show z - (w + l) = z - w + -l by abel, e, e', product_relation_smul_smul]
  congr 1
  refine mul_exp_eq_of_sum_eq _ _ _ _ _ _ ?_
  simp only [period_pairing_add_left_1, pairing_sub_left, pairing_neg_left, weighted_product_neg_right]
  ring

theorem exists_theta_translation_factor (h : ThetaTransformationLaw Λ H ϑ) {l m : Fin g → ℂ} (hl : l ∈ Λ) (hm : m ∈ Λ) (z w : Fin g → ℂ) : ∃ c : ℂ,
    first_factor_relation_of_product (ϑ (z + l + (w + m))) (ϑ (z + l - (w + m))) = c • first_factor_relation_of_product (ϑ (z + w)) (ϑ (z - w)) ∧
      first_factor_relation_of_product (first_factor_relation_of_product (ϑ (z + l)) (ϑ (z + l))) (first_factor_relation_of_product (ϑ (w + m)) (ϑ (-(w + m)))) = c • first_factor_relation_of_product (first_factor_relation_of_product (ϑ z) (ϑ z)) (first_factor_relation_of_product (ϑ w) (ϑ (-w))) := by
  obtain ⟨c, h1, h2⟩ := theta_product_translate h hl z (w + m)
  obtain ⟨d, h3, h4⟩ := theta_pair_lattice_translation h hm z w
  exact ⟨c * d, by rw [h1, h3, smul_smul], by rw [h2, h4, product_relation_smul_smul]⟩

end CanonicalHeights_1.P.ContinuousDifferentiability_2

open CanonicalHeights_1.P.ContinuousDifferentiability_2 in
theorem CanonicalHeights_1.P.canonical_height_finite_condition (hk : CanonicalHeights_1.siegel_uniformization_of_galois_compatibility) (period_lattice_transform : CanonicalHeights_1.valuation_family_scalar_condition) (cmp : CanonicalHeights_1.general_type_finite_sup_condition) : CanonicalHeights_1.height_symmetrization_error_bound := by
  intro g G _ e Λ u hb I _ H y hs
  obtain ⟨ϑ, hT, eva_108, wed_100⟩ := hs.ex
  obtain ⟨n, Λ', X, hle, hX⟩ := hb.proj_comp_smul_add
  obtain ⟨r, hr⟩ := DualLieFrames.T.exists_bounded_lattice_representatives hb.exists_kernel_vector_or_bounded_multiplier
  obtain ⟨B, hB⟩ := cmp ((Fin g → ℂ) × (Fin g → ℂ)) (I × I) ((I × I) × (I × I)) (Fin n × Fin n) e
    (fun p => first_factor_relation_of_product (ϑ (p.1 + p.2)) (ϑ (p.1 - p.2))) (fun p => first_factor_relation_of_product (first_factor_relation_of_product (ϑ p.1) (ϑ p.1)) (first_factor_relation_of_product (ϑ p.2) (ϑ (-p.2))))
    (fun p => first_factor_relation_of_product (X p.1) (X p.2)) (Metric.closedBall 0 r ×ˢ Metric.closedBall 0 r)
    (differentiable_first_factor_relation (hT.diff.comp (differentiable_fst.add differentiable_snd))
      (hT.diff.comp (differentiable_fst.sub differentiable_snd)))
    (differentiable_first_factor_relation (differentiable_first_factor_relation (hT.diff.comp differentiable_fst) (hT.diff.comp differentiable_fst))
      (differentiable_first_factor_relation (hT.diff.comp differentiable_snd) (hT.diff.comp differentiable_snd.neg)))
    (fun p => ⟨product_vector_ne_zero (eva_108 _) (eva_108 _), product_vector_ne_zero (product_vector_ne_zero (eva_108 _) (eva_108 _)) (product_vector_ne_zero (eva_108 _) (eva_108 _))⟩) (exists_homogeneous_tensor_poly hX)
    ((isCompact_closedBall _ _).prod (isCompact_closedBall _ _)) (by
      rintro ⟨z, w⟩
      obtain ⟨l, hl, h1⟩ := hr z
      obtain ⟨m, hm, h2⟩ := hr w
      obtain ⟨c, h3, h4⟩ := exists_theta_translation_factor hT (neg_mem hl) (neg_mem hm) (z + l) (w + m)
      rw [add_neg_cancel_right, add_neg_cancel_right] at h3 h4
      obtain ⟨c1, e1⟩ := (hX.inj z (z + l)).2 (by rw [sub_add_cancel_left]; exact neg_mem (hle hl))
      obtain ⟨c2, e2⟩ := (hX.inj w (w + m)).2 (by rw [sub_add_cancel_left]; exact neg_mem (hle hm))
      refine ⟨(z + l, w + m), ⟨h1, h2⟩, c, c1 * c2, h3, h4, ?_⟩
      show first_factor_relation_of_product (X z) (X w) = (c1 * c2) • first_factor_relation_of_product (X (z + l)) (X (w + m))
      rw [← product_relation_smul_smul, ← e1, ← e2])
  have hy : ∀ a, y a ≠ 0 := by
    intro a h0
    obtain ⟨z, hz⟩ := hb.exists_theta_mem_mul_with_smul_identity a
    obtain ⟨c, hc⟩ := wed_100 z a hz
    refine eva_108 z ?_
    rw [hc, h0]
    funext i
    simp
  have main : ∀ a b, |(CanonicalHeights_1.ht ∘ y) (a + b) + (CanonicalHeights_1.ht ∘ y) (a - b) - 2 * (CanonicalHeights_1.ht ∘ y) a - (CanonicalHeights_1.ht ∘ y) b -
      (CanonicalHeights_1.ht ∘ y) (-b)| ≤ B := by
    intro a b
    obtain ⟨z, hz⟩ := hb.exists_theta_mem_mul_with_smul_identity a
    obtain ⟨w, hw⟩ := hb.exists_theta_mem_mul_with_smul_identity b
    obtain ⟨c1, e1⟩ := wed_100 (z + w) (a + b) (add_mem hz hw)
    obtain ⟨c2, e2⟩ := wed_100 (z - w) (a - b) (sub_mem hz hw)
    obtain ⟨curve_point_vanishing_of_fiber_hypotheses, spe_100⟩ := wed_100 z a hz
    obtain ⟨integer_ring_criterion_of_saturation, finite_prime_condition_of_max_valuation_diff⟩ := wed_100 w b hw
    obtain ⟨curve_point_bound_of_auxiliary_bounds, integral_polynomial_hypothesis_of_aux_conditions⟩ := wed_100 (-w) (-b) (neg_mem hw)
    have h1 := hB (z, w) (CanonicalHeights_1.exists_ring_model_of_product_independence (y (a + b)) (y (a - b))) (CanonicalHeights_1.exists_ring_model_of_product_independence (CanonicalHeights_1.exists_ring_model_of_product_independence (y a) (y a)) (CanonicalHeights_1.exists_ring_model_of_product_independence (y b) (y (-b))))
      (c1 * c2) (curve_point_vanishing_of_fiber_hypotheses * curve_point_vanishing_of_fiber_hypotheses * (integer_ring_criterion_of_saturation * curve_point_bound_of_auxiliary_bounds)) (by
        show first_factor_relation_of_product (ϑ (z + w)) (ϑ (z - w)) = _
        rw [e1, e2, product_relation_smul_smul, product_relation_comp_embedding]) (by
        show first_factor_relation_of_product (first_factor_relation_of_product (ϑ z) (ϑ z)) (first_factor_relation_of_product (ϑ w) (ϑ (-w))) = _
        rw [spe_100, finite_prime_condition_of_max_valuation_diff, integral_polynomial_hypothesis_of_aux_conditions, product_relation_smul_smul, product_relation_smul_smul, product_relation_smul_smul, product_relation_comp_embedding, product_relation_comp_embedding, product_relation_comp_embedding])
    rw [(hk I I _ _).2.2.2.1 (hy _) (hy _),
      (hk (I × I) (I × I) _ _).2.2.2.1 (product_model_ne_zero (hy _) (hy _)) (product_model_ne_zero (hy _) (hy _)),
      (hk I I (y a) (y a)).2.2.2.1 (hy _) (hy _), (hk I I (y b) (y (-b))).2.2.2.1 (hy _) (hy _)] at h1
    simp only [Function.comp_apply]
    convert h1 using 2
    ring
  obtain ⟨h1, h2⟩ := period_lattice_transform G (CanonicalHeights_1.ht ∘ y) B (fun a => (hk I I (y a) (y a)).1) main
  exact ⟨h1, 4 * B, h2⟩
