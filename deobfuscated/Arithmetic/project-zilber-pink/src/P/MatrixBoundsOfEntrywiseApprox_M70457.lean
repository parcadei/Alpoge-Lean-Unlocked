import P.ExistsBoundedAnnihilatorOfAeval_M30289
import P.MapExpSubOfIntertwines_M53171

set_option autoImplicit false
noncomputable section
namespace finite_scale_index.polynomial_differentiation_condition_1.A
open Matrix finite_scale_index.L Filter Topology
open NormedSpace (exp)
open W (BoundedCentralizerWitness)
open analytic_on_complex_ball (differential_height_family_condition)
open N (ProductFieldAutomorphism)
open Z.PolynomialDifferentials_2 (finite_family_condition_mul)

lemma finite_dimensional_algebra_continuity {𝔸 E F : Type} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] [CompleteSpace 𝔸] [FiniteDimensional ℝ 𝔸] [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] [NormedAddCommGroup F] [NormedSpace ℝ F] (a : E →ₗ[ℝ] 𝔸) (l : 𝔸 →ₗ[ℝ] F)
    (q : 𝔸 →ₗ[ℝ] 𝔸 →ₗ[ℝ] F) (k : ∀ w, l w = 0 → w ∈ LinearMap.range a) {O : Set E} (hO : O ∈ 𝓝 0) :
    ∀ᶠ g in 𝓝 (1 : 𝔸), ∃ x ∈ O, ∃ w, g = exp (a x) * (1 + w) ∧ (l w = q w w → w = 0) := by
  obtain ⟨W, hW⟩ := (LinearMap.range a).exists_isCompl
  have := FiniteDimensional.complete ℝ (E × W)
  obtain ⟨K, -, hK⟩ := (l ∘ₗ W.subtype).exists_antilipschitzWith (LinearMap.ker_eq_bot'.2 fun w h =>
    Subtype.ext (Submodule.disjoint_def.1 hW.1 w (k w h) w.2))
  let Q := LinearMap.toContinuousLinearMap (LinearMap.toContinuousLinearMap.toLinearMap ∘ₗ q)
  have d := (N.AnalyticContinuity_9.addition_formula_derivatives (a ∘ₗ LinearMap.fst ℝ E W) LinearMap.id).fun_mul' ((W.subtypeL.comp
    (ContinuousLinearMap.snd ℝ E W)).hasStrictFDerivAt.const_add 1)
  have e := d.map_nhds_eq_of_surj (LinearMap.range_eq_top.2 fun g => by
    obtain ⟨_, ⟨x, rfl⟩, w, hw, rfl⟩ := Submodule.mem_sup.1 (hW.2.eq_top.ge (Submodule.mem_top (x := g)))
    exact ⟨(x, ⟨w, hw⟩), by simp [add_comm]⟩)
  simp only [map_zero, NormedSpace.exp_zero, LinearMap.id_apply, add_zero, mul_one] at e
  rw [← e, eventually_map]
  filter_upwards [continuousAt_fst.eventually hO, ((continuous_snd.norm.const_mul (K * ‖Q‖)).tendsto (0 : E × W)).eventually_lt_const
    (show _ < (1 : ℝ) by simp)] with p p1 p2
  refine ⟨p.1, p1, p.2, rfl, fun h => norm_eq_zero.1 (le_antisymm ?_ (norm_nonneg _))⟩
  have b := (hK.le_mul_norm (map_zero _) p.2).trans (mul_le_mul_of_nonneg_left ((congrArg norm h).trans_le (Q.le_opNorm₂ p.2 p.2)) K.2)
  change ‖p.2.1‖ ≤ _ at b
  change _ * ‖p.2.1‖ < 1 at p2
  nlinarith [norm_nonneg p.2.1]
lemma exp_continuous_at_zero_and_local_left_inv {𝔸 : Type} [NormedRing 𝔸] [NormedAlgebra ℝ 𝔸] [CompleteSpace 𝔸] :
    ContinuousAt exp (0 : 𝔸) ∧ ∃ s : 𝔸 → 𝔸, ∀ᶠ x in 𝓝 0, s (exp x) = x :=
  have h : HasStrictFDerivAt exp (ContinuousLinearEquiv.refl ℝ 𝔸 : 𝔸 →L[ℝ] 𝔸) 0 := hasStrictFDerivAt_exp_zero
  ⟨h.continuousAt, _, h.eventually_left_inverse⟩
lemma positive_square_root_unique {n : ℕ} {Q s s' : transform_compatible n ℝ} (h : Q.PosDef) (a : sᵀ * Q = Q * s) (a' : s'ᵀ * Q = Q * s') (p : ∀ v, 0 ≤ v ⬝ᵥ Q *ᵥ s *ᵥ v)
    (p' : ∀ v, 0 ≤ v ⬝ᵥ Q *ᵥ s' *ᵥ v) (e : s * s = s' * s') : s = s' := by
  obtain ⟨c⟩ := auxiliary_hypotheses_of_self_adjoint h a
  have z : ∀ w, w ⬝ᵥ Q *ᵥ w ≤ 0 → w = 0 := fun w k => by_contra fun o => (h.dotProduct_mulVec_pos o).not_ge k
  refine c.ext' fun t _ v k => by_contra fun o => ?_
  have mul_106 : s' *ᵥ s' *ᵥ v = (t * t) • v := by rw [mulVec_mulVec, ← e, ← mulVec_mulVec, k, mulVec_smul, k, smul_smul]
  rcases lt_trichotomy t 0 with l | l | l
  · have := p v
    rw [k, mulVec_smul, dotProduct_smul, smul_eq_mul] at this
    exact o (by rw [z v (nonpos_of_mul_nonneg_right this l), mulVec_zero, mulVec_zero])
  · rw [l, mul_zero, zero_smul] at mul_106
    rw [l, zero_smul] at k
    refine o (k.trans (z (s' *ᵥ v) (Eq.le ?_)).symm)
    have := congrArg (fun M => v ⬝ᵥ M *ᵥ s' *ᵥ v) a'
    simpa only [← mulVec_mulVec, dotProduct_mulVec v s'ᵀ, vecMul_transpose, mul_106, mulVec_zero, dotProduct_zero] using this
  have := p' (s' *ᵥ v - t • v)
  rw [show s' *ᵥ (s' *ᵥ v - t • v) = -t • (s' *ᵥ v - t • v) by rw [mulVec_sub, mul_106, mulVec_smul]; module, mulVec_smul,
    dotProduct_smul, smul_eq_mul] at this
  exact o (k.trans (sub_eq_zero.1 (z _ (nonpos_of_mul_nonneg_right this (neg_neg_of_pos l)))).symm)

variable {D : IsHypersurfacePresentation} {g h t : transform_compatible D.n ℝ} {x y : complex_coordinate_condition D.n ℝ}
lemma analytic_adjoint_family : Continuous (ad D.L ℝ) := (matrix_to_derivation_polynomial D.L ℝ).continuous_of_finiteDimensional
lemma tendsto_ad_zero : Tendsto (ad D.L ℝ) (𝓝 0) (𝓝 0) := analytic_adjoint_family.tendsto' _ _ ad_zero_2
lemma is_closed_matrix_condition : IsClosed {g | differential_height_family_condition D g} := by
  rw [show {g | differential_height_family_condition D g} = {g | gᵀ * scaled_mul_mem_filtration D.L ℝ * g = scaled_mul_mem_filtration D.L ℝ} ∩ ((⋂ x, {g | g * ad D.L ℝ x = ad D.L ℝ (g *ᵥ x) * g}) ∩
    ⋂ y ∈ D.X, (· *ᵥ y) ⁻¹' D.X) from Set.ext fun g => ⟨fun h => ⟨N.AnalyticDerivatives.automorphism_preserves_form h.1, Set.mem_iInter.2 h.1.2, Set.mem_iInter₂.2 h.2⟩,
      fun h => ⟨⟨(right_ne_zero_of_mul ((det_mul _ _).symm.trans_ne ((congrArg det h.1).trans_ne (killing_det_ne_zero D.mem)))).isUnit,
        Set.mem_iInter.1 h.2.1⟩, Set.mem_iInter₂.1 h.2.2⟩⟩]
  have c := fun y : complex_coordinate_condition D.n ℝ => (continuous_id (X := transform_compatible D.n ℝ)).matrix_mulVec (continuous_const (y := y))
  exact (isClosed_eq ((continuous_id.matrix_transpose.matrix_mul continuous_const).matrix_mul continuous_id) continuous_const).inter
    ((isClosed_iInter fun x => isClosed_eq (continuous_id.matrix_mul continuous_const) ((analytic_adjoint_family.comp (c x)).matrix_mul continuous_id)).inter
      (isClosed_biInter fun y _ => (map_mem_valuation_subring_iff D.mem).2.preimage (c y)))
lemma one_mem_bounded_centralizer : 1 ∈ BoundedCentralizerWitness D := mem_connectedComponentIn ⟨N.AnalyticDerivatives.identity_product_field_automorphism, fun y h => (one_mulVec y).symm ▸ h⟩
lemma finite_family_of_mem_centralizer (a : g ∈ BoundedCentralizerWitness D) : differential_height_family_condition D g := connectedComponentIn_subset {g | differential_height_family_condition D g} 1 a
lemma is_closed_bounded_centralizer_1 : IsClosed (BoundedCentralizerWitness D) := isClosed_of_closure_subset (isPreconnected_connectedComponentIn.closure.subset_connectedComponentIn
  (subset_closure one_mem_bounded_centralizer) (closure_minimal (connectedComponentIn_subset _ _) is_closed_matrix_condition))
lemma exp_ad_mem_centralizer (x : complex_coordinate_condition D.n ℝ) : exp (ad D.L ℝ x) ∈ BoundedCentralizerWitness D :=
  (isPreconnected_range (continuous_exp_smul_1 (ad D.L ℝ x))).subset_connectedComponentIn (x := 1) ⟨0, by simp⟩ (by
    rintro _ ⟨t, rfl⟩
    simp only [← ad_smul_of_comm_ring]
    exact exp_ad_preserves_locus D _) ⟨1, by simp⟩
lemma mul_mem_centralizer_of_witness (r : differential_height_family_condition D g) (a : t ∈ BoundedCentralizerWitness D) (b : g * t ∈ BoundedCentralizerWitness D) (k : h ∈ BoundedCentralizerWitness D) : g * h ∈ BoundedCentralizerWitness D := by
  rw [BoundedCentralizerWitness, connectedComponentIn_eq b]
  exact (isPreconnected_connectedComponentIn.image (g * ·) (continuous_const.matrix_mul continuous_id).continuousOn).subset_connectedComponentIn
    ⟨t, a, rfl⟩ (by rintro _ ⟨_, c, rfl⟩; exact finite_family_condition_mul r (finite_family_of_mem_centralizer c)) ⟨h, k, rfl⟩
lemma bounded_centralizer_mul_mem (a : g ∈ BoundedCentralizerWitness D) (k : h ∈ BoundedCentralizerWitness D) : g * h ∈ BoundedCentralizerWitness D := mul_mem_centralizer_of_witness (finite_family_of_mem_centralizer a) one_mem_bounded_centralizer ((mul_one g).symm ▸ a) k
lemma bounded_centralizer_inv (a : g ∈ BoundedCentralizerWitness D) : g⁻¹ ∈ BoundedCentralizerWitness D :=
  mul_one g⁻¹ ▸ mul_mem_centralizer_of_witness (analytic_on_complex_ball.P.finite_family_inv (finite_family_of_mem_centralizer a)) a ((nonsing_inv_mul g (finite_family_of_mem_centralizer a).1.1).symm ▸ one_mem_bounded_centralizer) one_mem_bounded_centralizer
open scoped Matrix.Norms.Operator in
lemma mab_100 {O : Set (complex_coordinate_condition D.n ℝ)} (hO : O ∈ 𝓝 0) : ∀ᶠ g in 𝓝 (1 : transform_compatible D.n ℝ), ProductFieldAutomorphism D g → ∃ x ∈ O, exp (ad D.L ℝ x) = g := by
  let e := fun i : Fin D.n => matrix_to_derivation_polynomial D.L ℝ ∘ₗ (mulVecBilin ℝ ℝ).flip (Pi.single i 1)
  refine (finite_dimensional_algebra_continuity (matrix_to_derivation_polynomial D.L ℝ) (LinearMap.pi fun i => LinearMap.mulRight ℝ (ad D.L ℝ (Pi.single i 1)) -
    LinearMap.mulLeft ℝ (ad D.L ℝ (Pi.single i 1)) - e i) (LinearMap.mk₂ ℝ (fun w w' i => e i w * w') (fun _ _ _ => funext fun _ => by
      simp [add_mul]) (fun _ _ _ => funext fun _ => by simp) (fun _ _ _ => funext fun _ => mul_add _ _ _) fun _ _ _ =>
        funext fun _ => mul_smul_comm _ _ _) (fun w k => ?_) hO).mono fun g ⟨x, hx, w, e1, e2⟩ a => ⟨x, hx, ?_⟩
  · obtain ⟨y, rfl⟩ := exists_ad_eq_of_derivation D.mem (δ := w) fun x => by
      have shifted_commutator_sandwich_eq_zero : ∀ i, ad D.L ℝ (w *ᵥ Pi.single i 1) = w * ad D.L ℝ (Pi.single i 1) - ad D.L ℝ (Pi.single i 1) * w := fun i =>
        (sub_eq_zero.1 (congrFun k i)).symm
      rw [pi_eq_sum_univ' x]
      simp only [mulVec_sum, mulVec_smul, ad_sum_1, ad_smul_of_comm_ring, shifted_commutator_sandwich_eq_zero, smul_sub, Finset.sum_sub_distrib, Finset.mul_sum, Finset.sum_mul,
        mul_smul_comm, smul_mul_assoc]
    exact ⟨y, rfl⟩
  have m := SurjectiveParabolicLieEndomorphism.mul (map_exp_ad_eq_conj (L := D.L) (-x)) a.2
  rw [show exp (ad D.L ℝ (-x)) * g = 1 + w from (congrArg _ e1).trans ((mul_assoc _ _ _).symm.trans ((congrArg (· * (1 + w))
    (ad_neg_2 x ▸ mul_eq_one_comm.1 (exp_mul_exp_neg _))).trans (one_mul _)))] at m
  rw [e2 (funext fun i => ?_), add_zero, mul_one] at e1
  · exact e1.symm
  have := m (Pi.single i 1)
  rw [add_mulVec, one_mulVec, ad_add_3] at this
  change w * _ - _ * w - ad D.L ℝ (w *ᵥ _) = ad D.L ℝ (w *ᵥ _) * w
  linear_combination (norm := noncomm_ring) this
lemma is_compact_centralizer_sublevel (hy : y ∈ D.X) (R : ℝ) : IsCompact {g ∈ BoundedCentralizerWitness D | deriv_div_sub_of_eigenvectors D y (g *ᵥ y) ≤ R} := by
  have c : Continuous (quadratic_forms_eq_sum_embeddings D y) := continuous_id.dotProduct (continuous_const.matrix_mulVec continuous_id)
  obtain ⟨B, hB⟩ := (exists_finite_valuation_cover_2 (mem_homogeneous_system_1 hy).2 R (isClosed_le c continuous_const) fun _ => id).isBounded.exists_norm_le
  obtain ⟨C, hC⟩ := analytic_on_complex_ball.P.large_degree_power_bounds (D := analytic_on_complex_ball.P.norm_leading_coeff_mul_le hy)
  refine (isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_Icc (a := -(|C| * (1 + (B + ‖y‖))))
    (b := |C| * (1 + (B + ‖y‖)))).of_isClosed_subset (is_closed_bounded_centralizer_1.inter (isClosed_le (c.comp ((continuous_id.matrix_mulVec
      continuous_const).sub continuous_const)) continuous_const)) fun g a i _ j _ => abs_le.1 ((hC g (finite_family_of_mem_centralizer a.1).1 i j).1.trans ?_)
  have := (norm_le_norm_sub_add (g *ᵥ y) y).trans (add_le_add_left (hB _ a.2) _)
  exact mul_le_mul (le_abs_self C) (add_le_add_right this 1) (by positivity) (abs_nonneg C)
lemma exists_polynomial_inverse_family (hy : y ∈ D.X) (hx : x ∈ D.X) : ∃ v, subset_polynomial D.L y v ∧ x = exp (ad D.L ℝ v) *ᵥ y ∧
    ∀ t, differential_height_family_condition D t → t *ᵥ x = x → t *ᵥ y = y → t *ᵥ v = v := by
  let V : Submodule ℝ (complex_coordinate_condition D.n ℝ) := ⟨⟨⟨{v | ∀ t, differential_height_family_condition D t → t *ᵥ x = x → t *ᵥ y = y → t *ᵥ v = v}, fun a b t r p q => by
    rw [mulVec_add, a t r p q, b t r p q]⟩, fun t _ _ _ => mulVec_zero t⟩, fun c v a t r p q => by rw [mulVec_smul, a t r p q]⟩
  have s : Lie.Sub D.L V := fun u a v b t r p q => (SurjectiveParabolicLieEndomorphism.exists_integral_commutator_expansion r.1.2 u v).trans (by rw [a t r p q, b t r p q]; rfl)
  obtain ⟨Y, a, b, c⟩ := fib_100.MatrixNorm_1.exists_adjoint_exponential hy s (s y fun _ _ _ => id) hx (V.sub_mem (fun _ _ p _ => p) fun _ _ _ => id)
  exact ⟨Y, b, c, a⟩
lemma trace_span_of_paired_scalars (hy : y ∈ D.X) : IsPreconnected {g ∈ BoundedCentralizerWitness D | g *ᵥ y = y} := by
  have Q := (mem_homogeneous_system_1 hy).2
  change (D.exists_exponential_summability y).PosDef at Q
  have u := Q.det_pos.ne'.isUnit
  have K : IsCompact {g ∈ BoundedCentralizerWitness D | g *ᵥ y = y} := (is_compact_centralizer_sublevel hy 0).of_isClosed_subset (is_closed_bounded_centralizer_1.inter (isClosed_eq
    (continuous_id.matrix_mulVec continuous_const) continuous_const)) fun g a => ⟨a.1, by simp [deriv_div_sub_of_eigenvectors, quadratic_forms_eq_sum_embeddings, a.2]⟩
  have o : ∀ k ∈ {g ∈ BoundedCentralizerWitness D | g *ᵥ y = y}, kᵀ * D.exists_exponential_summability y * k = D.exists_exponential_summability y := fun k a => by
    have := analytic_on_complex_ball.P.form_matrix_transform (finite_family_of_mem_centralizer (bounded_centralizer_inv a.1)).1 (k *ᵥ y)
    rw [(lie_isomorphism_of_finite_family (finite_family_of_mem_centralizer a.1)).matrix_evaluations_eq_on_domain, a.2, nonsing_inv_nonsing_inv _ (finite_family_of_mem_centralizer a.1).1.1] at this
    exact (mul_assoc _ _ _).trans this.symm
  let S := fun A : Set (transform_compatible D.n ℝ) => Prod.fst '' {p : transform_compatible D.n ℝ × ↥({g ∈ BoundedCentralizerWitness D | g *ᵥ y = y} ∩ A) |
    (p.2.1 * p.1)ᵀ * D.exists_exponential_summability y = D.exists_exponential_summability y * (p.2.1 * p.1) ∧ ∀ v, 0 ≤ v ⬝ᵥ D.exists_exponential_summability y *ᵥ (p.2.1 * p.1) *ᵥ v}
  have cl : ∀ A, IsClosed A → IsClosed (S A) := fun A a => by
    have := isCompact_iff_compactSpace.1 (K.inter_right a)
    have c : Continuous fun p : transform_compatible D.n ℝ × ↥({g ∈ BoundedCentralizerWitness D | g *ᵥ y = y} ∩ A) => p.2.1 * p.1 :=
      (continuous_subtype_val.comp continuous_snd).matrix_mul continuous_fst
    refine isClosedMap_fst_of_compactSpace _ (IsClosed.and (isClosed_eq (c.matrix_transpose.matrix_mul continuous_const)
      (continuous_const.matrix_mul c)) ?_)
    rw [Set.setOf_forall]
    exact isClosed_iInter fun v => isClosed_le continuous_const (continuous_const.dotProduct
      (continuous_const.matrix_mulVec (c.matrix_mulVec continuous_const)))
  have ne : ∀ A, ({g ∈ BoundedCentralizerWitness D | g *ᵥ y = y} ∩ A).Nonempty → (BoundedCentralizerWitness D ∩ S A).Nonempty := fun A ⟨k, a⟩ =>
    ⟨k⁻¹, bounded_centralizer_inv a.1.1, (k⁻¹, ⟨k, a⟩), by
      simp only [Set.mem_setOf_eq, (lie_isomorphism_of_finite_family (finite_family_of_mem_centralizer a.1.1)).e, transpose_one, one_mul, mul_one, one_mulVec, true_and]
      exact Q.posSemidef.dotProduct_mulVec_nonneg, rfl⟩
  refine isPreconnected_closed_iff.2 fun A B a b local_orbit_comparison n746359 power_bounds_of_rank_le => ?_
  obtain ⟨g, m, ⟨⟨_, k⟩, p, rfl⟩, ⟨_, k'⟩, p', rfl⟩ := isPreconnected_closed_iff.1 isPreconnected_connectedComponentIn _ _ (cl A a) (cl B b)
    (fun g (m : g ∈ BoundedCentralizerWitness D) => by
      obtain ⟨v, p, e, -⟩ := exists_polynomial_inverse_family hy ((finite_family_of_mem_centralizer (bounded_centralizer_inv m)).2 y hy)
      have s : (D.exists_exponential_summability y * exp (-ad D.L ℝ v)).PosDef := (p.ex (mem_homogeneous_system_1 hy)).2.2.1
      have k : exp (-ad D.L ℝ v) * g⁻¹ ∈ {g ∈ BoundedCentralizerWitness D | g *ᵥ y = y} := ⟨bounded_centralizer_mul_mem (ad_neg_2 v ▸ exp_ad_mem_centralizer (-v)) (bounded_centralizer_inv m), by
        rw [← mulVec_mulVec, e, mulVec_mulVec, mul_eq_one_comm.1 (exp_mul_exp_neg _), one_mulVec]⟩
      have z : ∀ A (c : _ ∈ A), g ∈ S A := fun A c => ⟨(g, ⟨_, k, c⟩), by
        simp only [Set.mem_setOf_eq, mul_assoc, (lie_isomorphism_of_finite_family (finite_family_of_mem_centralizer m)).e', mul_one, mulVec_mulVec]
        exact ⟨by simpa [Q.1.eq, show (D.exists_exponential_summability y)ᵀ = _ from Q.1.eq] using s.1.eq, s.posSemidef.dotProduct_mulVec_nonneg⟩, rfl⟩
      exact (local_orbit_comparison k).imp (z A) (z B)) (ne A n746359) (ne B power_bounds_of_rank_le)
  have z : ∀ k g, k ∈ {g ∈ BoundedCentralizerWitness D | g *ᵥ y = y} → (k * g)ᵀ * D.exists_exponential_summability y = D.exists_exponential_summability y * (k * g) →
      D.exists_exponential_summability y * (k * g * (k * g)) = gᵀ * D.exists_exponential_summability y * g := fun k g a e => by
    rw [← mul_assoc, ← e, transpose_mul, mul_assoc gᵀ, mul_assoc gᵀ, ← mul_assoc _ k, o k a, mul_assoc]
  have e := ((isUnit_iff_isUnit_det _).2 (finite_family_of_mem_centralizer m).1.1).mul_right_cancel (positive_square_root_unique Q p.1 p'.1 p.2 p'.2
    (((isUnit_iff_isUnit_det _).2 u).mul_left_cancel ((z _ _ k.2.1 p.1).trans (z _ _ k'.2.1 p'.1).symm)))
  exact ⟨k, k.2.1, k.2.2, (show k.1 = k'.1 from e) ▸ k'.2.2⟩
open scoped Matrix.Norms.Operator in
lemma exists_local_intertwiner (a : differential_height_family_condition D t) (tt : t * t = 1) {O : Set (transform_compatible D.n ℝ)} (hO : O ∈ 𝓝 1) :
    ∀ᶠ l in 𝓝 t, ProductFieldAutomorphism D l → l * l = 1 → ∃ u ∈ BoundedCentralizerWitness D ∩ O, l * u = u * t := by
  obtain ⟨c, s, hs⟩ := exp_continuous_at_zero_and_local_left_inv (𝔸 := transform_compatible D.n ℝ)
  have t0 : ∀ f : complex_coordinate_condition D.n ℝ →ₗ[ℝ] complex_coordinate_condition D.n ℝ, Tendsto (fun x => ad D.L ℝ (f x)) (𝓝 0) (𝓝 0) := fun f =>
    tendsto_ad_zero.comp (f.continuous_of_finiteDimensional.tendsto' _ _ f.map_zero)
  have exists_alg_equiv_of_fixed_values : ∀ x, exp (ad D.L ℝ (t *ᵥ x)) = t * exp (ad D.L ℝ x) * t := fun x => by
    rw [(lie_isomorphism_of_finite_family a).ad, Matrix.exp_conj _ _ ((isUnit_iff_isUnit_det t).2 a.1.1), inv_eq_right_inv tt]
  filter_upwards [((continuous_id.matrix_mul continuous_const).tendsto' t 1 tt).eventually (mab_100 (((t0 t.mulVecLin).eventually hs).and
    (((t0 (-LinearMap.id)).eventually hs).and ((c.tendsto.comp (t0 ((2⁻¹ : ℝ) • LinearMap.id))).eventually
      (NormedSpace.exp_zero (𝔸 := transform_compatible D.n ℝ) ▸ hO :)))))] with l k b opposite_eigenvalues_mul_eq_one
  obtain ⟨x, ⟨x1, deformed_anticommutator, cubic_parameter_bound⟩, e⟩ := k (N.AnalyticDerivatives.matrix_condition_mul_1 b a.1)
  replace e : exp (ad D.L ℝ x) = l * t := e
  have e1 : exp (ad D.L ℝ (t *ᵥ x)) = exp (ad D.L ℝ (-x)) := by
    rw [exists_alg_equiv_of_fixed_values, ad_neg_2, e, mul_assoc, mul_assoc, tt, mul_one]
    exact left_inv_eq_right_inv (a := l * t) (by rw [mul_assoc, ← mul_assoc l, opposite_eigenvalues_mul_eq_one, one_mul, tt]) (e ▸ exp_mul_exp_neg _)
  have e2 : t *ᵥ x = -x := ad_injective_1 D.mem (x1.symm.trans ((congrArg s e1).trans deformed_anticommutator))
  have spe_100 := exists_alg_equiv_of_fixed_values ((2⁻¹ : ℝ) • x)
  have finite_prime_condition_of_max_valuation_diff : exp (ad D.L ℝ ((2⁻¹ : ℝ) • x)) * exp (ad D.L ℝ ((2⁻¹ : ℝ) • x)) = l * t := by
    rw [← Matrix.exp_add_of_commute _ _ (Commute.refl _), ← ad_add_3, ← add_smul, ← e]; norm_num
  rw [mulVec_smul, e2, smul_neg, ad_neg_2] at spe_100
  refine ⟨_, ⟨exp_ad_mem_centralizer ((2⁻¹ : ℝ) • x), cubic_parameter_bound⟩, ?_⟩
  have integral_polynomial_hypothesis_of_aux_conditions := exp_mul_exp_neg (ad D.L ℝ ((2⁻¹ : ℝ) • x))
  rw [spe_100] at integral_polynomial_hypothesis_of_aux_conditions
  generalize exp (ad D.L ℝ ((2⁻¹ : ℝ) • x)) = u at finite_prime_condition_of_max_valuation_diff integral_polynomial_hypothesis_of_aux_conditions
  calc l * u = l * t * (t * u * t) * t := by rw [mul_assoc, mul_assoc (t * u), tt, mul_one, mul_assoc, ← mul_assoc t, tt, one_mul]
    _ = u * t := by rw [← finite_prime_condition_of_max_valuation_diff, mul_assoc u, integral_polynomial_hypothesis_of_aux_conditions, mul_one]

theorem exists_generic_point_of_prime : prime_power_residue_ring := fun _ => ⟨is_closed_bounded_centralizer_1, exp_ad_mem_centralizer, fun _ a => ⟨finite_family_of_mem_centralizer a, bounded_centralizer_inv a, fun _ => bounded_centralizer_mul_mem a⟩,
  fun _ hO => eventually_nhdsWithin_iff.2 (mab_100 hO), fun _ hy => ⟨is_compact_centralizer_sublevel hy, trace_span_of_paired_scalars hy,
    fun _ hx => (exists_polynomial_inverse_family hy hx).imp fun _ h => ⟨(mem_fiber_iff (mem_homogeneous_system_1 hy)).2 h.1, h.2⟩, fun _ i _ => exists_local_intertwiner i.1 i.2.1⟩⟩

end finite_scale_index.polynomial_differentiation_condition_1.A
