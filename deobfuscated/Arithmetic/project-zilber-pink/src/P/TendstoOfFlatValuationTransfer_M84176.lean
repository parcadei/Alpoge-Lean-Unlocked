import P.ExistsBoundedIntegerKernelGenerators_M39599
import P.DerivationFrameBaseChange_M10000
import P.ArithmeticAction_M86749
import P.ExpMulExpNeg_M62028

set_option autoImplicit false
set_option pp.maxSteps 400
noncomputable section
namespace finite_scale_index.integral_polynomial_hypothesis.vector_submodule_of_matrix
open Matrix finite_scale_index.L finite_scale_index.LT finite_scale_index.LT.A.K finite_scale_index.indexed_polynomial_row.R Filter Topology
open Algebra (adjoin commute_of_mem_adjoin_singleton_of_commute commute_of_mem_adjoin_self)
open indexed_polynomial_row (polynomial_base exists_spanning_field_generators matrix_complexity map_aeval_eq_zero_of_ker_le satisfies_hypersurface_equations)
open polynomial_differentiation_condition_1 (com_124)
variable {n : ℕ} {L : IntegralLieBracket n} {A B M N X e ω : transform_compatible n ℂ} {S W : polynomial_base n ℂ} {a b u v w x : complex_coordinate_condition n ℂ} {μ : ℂ}

theorem polynomial_lift_specialization (h : ∀ μ ∈ spectrum ℂ A, μ = 0) : IsNilpotent A := by
  have e := (IsAlgClosed.splits A.charpoly).eq_prod_roots_of_monic A.charpoly_monic
  rw [Multiset.eq_replicate_card.2 fun μ m => h μ (mem_spectrum_iff_isRoot_charpoly.2 (Polynomial.isRoot_of_mem_roots m))] at e
  exact ⟨A.charpoly.roots.card, by simpa using (congrArg (Polynomial.aeval A) e).symm.trans A.aeval_self_charpoly⟩
theorem nilpotent_mul_vec_eq_zero_of_eigenvector (h : IsNilpotent N) (e : N *ᵥ v = μ • v) : N *ᵥ v = 0 := by
  obtain ⟨k, h⟩ := h
  have := polynomial_intertwine_of_linear N (.X ^ k) μ v e
  simp only [map_pow, Polynomial.aeval_X, h, zero_mulVec, Polynomial.eval_pow, Polynomial.eval_X] at this
  rw [e]
  exact smul_eq_zero.2 ((smul_eq_zero.1 this.symm).imp_left eq_zero_of_pow_eq_zero)
theorem valuation_comap_is_equiv (c : Commute A B) (v : complex_coordinate_condition n ℂ) : A *ᵥ B *ᵥ v = B *ᵥ A *ᵥ v := by
  rw [mulVec_mulVec, c.eq, mulVec_mulVec]
theorem exists_common_eigenvector (c : Commute B A) (m : μ ∈ spectrum ℂ B) : ∃ w, w ≠ 0 ∧ B *ᵥ w = μ • w ∧ ∃ χ : ℂ, A *ᵥ w = χ • w := by
  obtain ⟨v, z, e⟩ := mem_spec_iff.1 m
  obtain ⟨w, p, q⟩ := exists_eigenvector_mem_invariant (A := A) (W := LinearMap.eqLocus B.mulVecLin (μ • (.id : complex_coordinate_condition n ℂ →ₗ[ℂ] complex_coordinate_condition n ℂ)))
    (fun w (k : B *ᵥ w = μ • w) => show B *ᵥ A *ᵥ w = μ • A *ᵥ w by rw [valuation_comap_is_equiv c, k, mulVec_smul]) e z
  exact ⟨w, q.1, p, q.2⟩
theorem tendsto_of_flat_valuation_transfer (c : Commute A B) (h : ∀ z : ℂ, matrix_complexity (A + z • B) ≤ matrix_complexity A) : ∃ M ∈ adjoin ℂ {A}, IsNilpotent (B - M) := by
  obtain ⟨P, hP⟩ : ∃ P : Set (ℂ × ℂ), ∀ p, p ∈ P ↔ ∃ v, v ≠ 0 ∧ A *ᵥ v = p.1 • v ∧ B *ᵥ v = p.2 • v := ⟨setOf _, fun _ => Iff.rfl⟩
  have f : P.Finite := (A.finite_spectrum.prod B.finite_spectrum).subset fun p m => ((hP p).1 m).elim fun v k =>
    ⟨mem_spec_iff.2 ⟨v, k.1, k.2.1⟩, mem_spec_iff.2 ⟨v, k.1, k.2.2⟩⟩
  obtain ⟨z, hz⟩ := (f.image2 (fun p q : ℂ × ℂ => (p.1 - q.1) / (q.2 - p.2)) f).exists_notMem
  have i : Set.InjOn Prod.fst P := Set.injOn_of_ncard_image_eq (le_antisymm (Set.ncard_image_le f)
    ((Set.ncard_le_ncard_of_injOn (fun p => p.1 + z * p.2) (fun p m => ((hP p).1 m).elim fun v k => mem_spec_iff.2 ⟨v, k.1, by
      rw [add_mulVec, smul_mulVec, k.2.1, k.2.2, add_smul, mul_smul]⟩) (fun p m q m' (t : _ + _ = _ + _) => by
        have : q.2 = p.2 := by_contra fun k => hz ⟨p, m, q, m', (div_eq_iff (sub_ne_zero.2 k)).2 (by linear_combination t)⟩
        exact Prod.ext (by rw [this] at t; exact add_right_cancel t) this.symm) (A + z • B).finite_spectrum).trans
      ((h z).trans (Set.ncard_le_ncard (fun χ m => by
        obtain ⟨w, a, b, l, d⟩ := exists_common_eigenvector c m
        exact ⟨(χ, l), (hP _).2 ⟨w, a, b, d⟩, rfl⟩) (f.image _))))) f
  obtain ⟨M, m, k⟩ := exists_bifiltration_of_centralizes A fun χ => (Function.invFunOn Prod.fst P χ).2
  refine ⟨M, m, polynomial_lift_specialization fun μ t => ?_⟩
  obtain ⟨w, a, b, χ, d⟩ := exists_common_eigenvector (c.symm.sub_left (commute_of_mem_adjoin_self m).symm) t
  rw [sub_mulVec, k χ w d, sub_eq_iff_eq_add, ← add_smul] at b
  exact add_eq_right.1 (congrArg Prod.snd (i.leftInvOn_invFunOn ((hP (χ, _)).2 ⟨w, a, d, b⟩))).symm
theorem cont_diff_and_polynomial_of_linear_generators (total_degree_X_and_coeff_le_one : Commute X A) (cN : Commute N A) (k : IsNilpotent N) (h : ∃ M ∈ adjoin ℂ {A}, IsNilpotent (X - M))
    (h' : ∃ M ∈ adjoin ℂ {A}, IsNilpotent (N + X - M)) : (N * X).trace = 0 := by
  obtain ⟨M, m, h⟩ := h
  obtain ⟨M', m', h'⟩ := h'
  have z : ∀ {P Q : transform_compatible n ℂ}, Commute P Q → IsNilpotent Q → (P * Q).trace = 0 := fun c q =>
    (isNilpotent_trace_of_isNilpotent (c.isNilpotent_mul_left q)).eq_zero
  have c := fun {Y} => commute_of_mem_adjoin_singleton_of_commute (a := Y) m
  have c' := fun {Y} => commute_of_mem_adjoin_singleton_of_commute (a := Y) m'
  have d := c' (c (.refl A)).symm
  have t1 := z ((Commute.refl X).sub_right (c total_degree_X_and_coeff_le_one)) h
  have matrix_submodule_bound_combined := z ((Commute.refl _).sub_right (c' (cN.add_left total_degree_X_and_coeff_le_one))) h'
  have valuation_of_lie_reduction_1 := z ((c (cN.add_left total_degree_X_and_coeff_le_one)).symm.sub_right d) h'
  have polynomial_criterion_of_valuation_reduction := z ((c' total_degree_X_and_coeff_le_one).symm.sub_right d.symm) h
  simp only [mul_sub, mul_add, add_mul, trace_add, trace_sub, trace_mul_comm X N, (c total_degree_X_and_coeff_le_one).eq, (c' total_degree_X_and_coeff_le_one).eq, (c' cN).eq, d.eq,
    z (c cN).symm k, z (c' cN).symm k, z (.refl N) k] at t1 matrix_submodule_bound_combined valuation_of_lie_reduction_1 polynomial_criterion_of_valuation_reduction
  linear_combination (matrix_submodule_bound_combined - t1 + polynomial_criterion_of_valuation_reduction - valuation_of_lie_reduction_1) / 2
theorem matrix_eq_zero_of_commute (d : ideal_tuple_condition A) (d' : ideal_tuple_condition B) (c : Commute B A) (h : ∀ (μ ν : ℂ) v, A *ᵥ v = μ • v → B *ᵥ v = ν • v → M *ᵥ v = 0) : M = 0 := by
  classical
  refine d.ext fun μ v e => ?_
  obtain ⟨P, m, k⟩ := exists_bifiltration_of_centralizes A fun t => if t = μ then 1 else 0
  have p : A * P = μ • P := d.ext fun t w f => by
    rw [← mulVec_mulVec, smul_mulVec, k t w f, mulVec_smul, f]
    by_cases q : t = μ <;> simp [q]
  have q : M * P = 0 := d'.ext fun ν w f => by
    rw [← mulVec_mulVec, zero_mulVec]
    exact h μ ν _ (by rw [mulVec_mulVec, p, smul_mulVec]) (by
      rw [valuation_comap_is_equiv (commute_of_mem_adjoin_singleton_of_commute m c), f, mulVec_smul])
  simpa [← mulVec_mulVec, k μ v e] using congrArg (· *ᵥ v) q
theorem exists_branched_fibers_and_pullback (h : ∀ᶠ t in 𝓝 (0 : ℂ), (A + t • B).det = 0) : (A + B).det = 0 := by
  have d : Differentiable ℂ fun t : ℂ => (A + t • B).det := by
    simp only [det_apply', Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    fun_prop
  simpa using congrFun (AnalyticOnNhd.eq_of_eventuallyEq (fun t _ => d.analyticAt t) (analyticOnNhd_const (v := 0)) h) 1
open scoped Matrix.Norms.Operator in
theorem exists_finite_valuation_neighborhood (a : complex_coordinate_condition n ℂ →ₗ[ℂ] transform_compatible n ℂ) (h : ∀ v, M *ᵥ v + a v *ᵥ u = v) : ∀ᶠ x in 𝓝 u, ∃ v, NormedSpace.exp (a v) *ᵥ (u + M *ᵥ v) = x := by
  let B : transform_compatible n ℂ →L[ℂ] complex_coordinate_condition n ℂ →L[ℂ] complex_coordinate_condition n ℂ := (toLin'.trans LinearMap.toContinuousLinearMap).toLinearMap.toContinuousLinearMap
  have h1 : HasStrictFDerivAt NormedSpace.exp (1 : transform_compatible n ℂ →L[ℂ] transform_compatible n ℂ) (a.toContinuousLinearMap 0) :=
    (map_zero a.toContinuousLinearMap).symm ▸ hasStrictFDerivAt_exp_zero
  obtain ⟨f, f1, f2⟩ : ∃ f : complex_coordinate_condition n ℂ →L[ℂ] complex_coordinate_condition n ℂ, (∀ v, f v = M *ᵥ v + a v *ᵥ u) ∧
      HasStrictFDerivAt (fun v => NormedSpace.exp (a v) *ᵥ (u + M *ᵥ v)) f 0 := ⟨_, fun v => by simp [B, add_comm]; rfl,
    ((B.hasStrictFDerivAt.comp 0 (h1.comp 0 a.toContinuousLinearMap.hasStrictFDerivAt)).clm_apply
      ((B M).hasStrictFDerivAt.const_add u) :)⟩
  have := f2.map_nhds_eq_of_surj (LinearMap.range_eq_top.2 fun v => ⟨v, (f1 v).trans (h v)⟩)
  rw [map_zero, NormedSpace.exp_zero, mulVec_zero, add_zero, one_mulVec] at this
  exact this.ge range_mem_map

variable (L S) in
def PeriodGrowthBounds : polynomial_base n ℂ := ⨅ a ∈ S, LinearMap.ker (ad L ℂ a).mulVecLin
theorem mem_period_growth_bounds_iff_ad_mul_vec_eq_zero : x ∈ PeriodGrowthBounds L S ↔ ∀ a ∈ S, ad L ℂ a *ᵥ x = 0 := by
  simp only [PeriodGrowthBounds, Submodule.mem_iInf, LinearMap.mem_ker, mulVecLin_apply]
theorem eq_zero_of_central_trace_vanishes (s : InvariantLieSubalgebra L S) (m : x ∈ PeriodGrowthBounds L S) (h : ∀ y ∈ PeriodGrowthBounds L S, killing_pairing_ne_zero L x y = 0) : x = 0 := by
  obtain ⟨c, c1, c2, curve_point_vanishing_of_fiber_hypotheses⟩ := s.inv
  exact curve_point_vanishing_of_fiber_hypotheses x (h _ (mem_period_growth_bounds_iff_ad_mul_vec_eq_zero.2 fun a k => curve_point_vanishing_of_fiber_hypotheses _ (by
    rw [show c (ad L ℂ a *ᵥ c x) = 0 from (c1 a x).trans (mem_period_growth_bounds_iff_ad_mul_vec_eq_zero.1 m _ (c2 a k)), killing_pairing_ne_zero, mulVec_zero, dotProduct_zero])))
theorem pairing_vanishes_of_centralizer (d : ideal_tuple_condition (ad L ℂ a)) (N : ∀ y ∈ W, ad L ℂ a *ᵥ y ∈ W) (k : ad L ℂ a *ᵥ x = 0)
    (h : ∀ y ∈ W, ad L ℂ a *ᵥ y = 0 → killing_pairing_ne_zero L x y = 0) : ∀ y ∈ W, killing_pairing_ne_zero L x y = 0 := by
  intro y m
  obtain ⟨M, p, q⟩ := d.weighted_monomial_mem
  have := h _ (sub_mem m (trace_span_of_paired_scalars p N _ (N y m))) (q y).1
  rwa [killing_pairing_ne_zero, mulVec_sub, dotProduct_sub, (q y).2, sub_eq_add_neg, ← ad_skew_adjoint, k, zero_dotProduct, add_zero] at this
variable (L S e) in
def IsScaledOrthogonalProjection : Prop := e * e = e ∧ (∀ a b, killing_pairing_ne_zero L (e *ᵥ a) b = killing_pairing_ne_zero L a (e *ᵥ b)) ∧ LinearMap.range e.mulVecLin = S
theorem IsScaledOrthogonalProjection.pow_mul_mem_of_span_mul_le (p : IsScaledOrthogonalProjection L e S) : x ∈ S ↔ e *ᵥ x = x := by
  exact ⟨fun m => (p.2.2.ge m).elim fun y k => by rw [← k, mulVecLin_apply, mulVec_mulVec, p.1], fun k => p.2.2.le ⟨x, k⟩⟩
theorem IsScaledOrthogonalProjection.le (p : IsScaledOrthogonalProjection L e S) (x : complex_coordinate_condition n ℂ) : e *ᵥ x ∈ S := by
  exact p.2.2.le ⟨x, rfl⟩
theorem IsScaledOrthogonalProjection.adjoint_commutator_estimate (p : IsScaledOrthogonalProjection L e W) (s : InvariantLieSubalgebra L S) (N : ∀ y ∈ W, ad L ℂ a *ᵥ y ∈ W) : Commute (ad L ℂ a) e := by
  refine ext_iff_mulVec.2 fun x => s.ext fun y => ?_
  rw [← mulVec_mulVec, ← mulVec_mulVec, ← p.pow_mul_mem_of_span_mul_le.1 (N _ (p.le x)), p.2.1, p.2.1, killing_pairing_ne_zero, killing_pairing_ne_zero, ad_skew_adjoint, ad_skew_adjoint]
  exact congrArg _ ((p.2.1 _ _).trans (congrArg _ (p.pow_mul_mem_of_span_mul_le.1 (N _ (p.le y)))))
theorem analytic_domain_of_eval_ne_zero (x : complex_coordinate_condition n ℚ) : ad L ℂ (rational_to_complex_linear n x) = com_124 (ad L ℚ x) := by
  change ad L ℂ (fun i => (x i : ℂ)) = _
  ext i j; simp [ad, com_124, Matrix.sum_apply]
theorem exists_scaled_comparison_maps (φ : ℂ →ₗ[ℚ] ℚ) {x : complex_coordinate_condition n ℚ} (h : ad L ℂ (rational_to_complex_linear n x) *ᵥ w = 0) : ad L ℚ x *ᵥ (φ ∘ w) = 0 := by
  rw [analytic_domain_of_eval_ne_zero] at h
  exact funext fun i => by simpa [com_124, mulVec, dotProduct, ← Rat.smul_def] using congrArg φ (congrFun h i)
theorem mem_inf_ad_ker (s : InvariantLieSubalgebra L S) (d : ideal_tuple_condition (ad L ℂ a)) (N : ∀ y ∈ S, ad L ℂ a *ᵥ y ∈ S) (m : x ∈ S)
    (r : ∀ w, ad L ℂ x *ᵥ w = 0 → w ∈ S ⊔ PeriodGrowthBounds L S) (h : ∀ t ∈ S, ad L ℂ a *ᵥ t = 0 → ad L ℂ t *ᵥ b = 0) :
    b ∈ S ⊓ LinearMap.ker (ad L ℂ a).mulVecLin ⊔ PeriodGrowthBounds L S := by
  obtain ⟨e, valuation_bound_polynomial_eval : IsScaledOrthogonalProjection L e S⟩ := proj (M := S) fun w => s.eq_zero_of_pairing_vanishes_1
  obtain ⟨g, function_subring_on : IsScaledOrthogonalProjection L g (S ⊔ PeriodGrowthBounds L S)⟩ := proj (L := L) (M := S ⊔ PeriodGrowthBounds L S) fun w k t => by
    obtain ⟨y, p, c, q, rfl⟩ := Submodule.mem_sup.1 k
    obtain rfl := s.eq_zero_of_pairing_vanishes_1 p fun z o => by
      have := t z (Submodule.mem_sup_left o)
      rwa [killing_pairing_ne_zero, add_dotProduct, show c ⬝ᵥ _ = 0 from s.eve_101 c (mem_period_growth_bounds_iff_ad_mul_vec_eq_zero.1 q) z o, add_zero] at this
    exact eq_zero_of_central_trace_vanishes s (add_mem (zero_mem _) q) fun z o => t z (Submodule.mem_sup_right o)
  have cg : ∀ z ∈ S, Commute (ad L ℂ z) g := fun z k => function_subring_on.adjoint_commutator_estimate s fun y o => by
    obtain ⟨y, p, c, q, rfl⟩ := Submodule.mem_sup.1 o
    rw [mulVec_add, mem_period_growth_bounds_iff_ad_mul_vec_eq_zero.1 q z k, add_zero]
    exact Submodule.mem_sup_left (s.sub z k y p)
  obtain ⟨u, u1, mem_subfield_of_algebraic_sequence⟩ := exists_approx_of_decomposition_invariant s.sub (fun w => s.eq_zero_of_pairing_vanishes_1) N
  replace mem_subfield_of_algebraic_sequence : ∀ y ∈ S, ad L ℂ a *ᵥ y = ad L ℂ u *ᵥ y := fun y k => by
    rw [← sub_eq_zero, ← sub_mulVec, ← ad_sub_1, (mem_subfield_of_algebraic_sequence y k).2]
  have triple_sub_one_mul_eq_zero := (mem_subfield_of_algebraic_sequence u u1).trans (ad_mul_vec_self_1 u)
  suffices k : b - g *ᵥ b = 0 by
    obtain ⟨y, p, c, q, rfl⟩ := Submodule.mem_sup.1 (function_subring_on.pow_mul_mem_of_span_mul_le.2 (sub_eq_zero.1 k).symm)
    refine Submodule.add_mem_sup ⟨p, (mem_subfield_of_algebraic_sequence y p).trans ?_⟩ q
    rw [← h u u1 triple_sub_one_mul_eq_zero, mulVec_add, mem_period_growth_bounds_iff_ad_mul_vec_eq_zero.1 q u u1, add_zero]
  by_contra z
  obtain ⟨M, p, q⟩ := d.weighted_monomial_mem
  have ce := valuation_bound_polynomial_eval.adjoint_commutator_estimate s N
  have o := exists_finite_valuation_neighborhood (M := 1 - M * ad L ℂ a * e) (u := u) (matrix_to_derivation_polynomial L ℂ ∘ₗ (-(M * e)).mulVecLin) fun v => by
    change _ + ad L ℂ (-(M * e) *ᵥ v) *ᵥ u = v
    rw [ad_mul_vec_eq_neg_swap, neg_mulVec, mulVec_neg, neg_neg, ← mulVec_mulVec, ← mem_subfield_of_algebraic_sequence _ (trace_span_of_paired_scalars p N _ (valuation_bound_polynomial_eval.le v)), ← (q _).2, sub_mulVec, one_mulVec,
      ← mulVec_mulVec, ← mulVec_mulVec, sub_add_cancel]
  have t : Tendsto (fun t : ℂ => u + t • (x - u)) (𝓝 0) (𝓝 u) := Continuous.tendsto' (by fun_prop) _ _ (by simp)
  have gg : g * (1 - g) = 0 := by rw [mul_sub, mul_one, function_subring_on.1, sub_self]
  obtain ⟨w, wei_121, k⟩ := exists_mulVec_eq_zero_iff.2 (exists_branched_fibers_and_pullback (A := g + ad L ℂ u * (1 - g)) (B := ad L ℂ (x - u) * (1 - g))
    ((t.eventually o).mono fun t ⟨v, k⟩ => by
      obtain ⟨y, mixed_anticommutator_eq_scaled_delta, k⟩ : ∃ y ∈ S, NormedSpace.exp (ad L ℂ y) *ᵥ (u + (1 - M * ad L ℂ a * e) *ᵥ v) = u + t • (x - u) :=
        ⟨-(M * e) *ᵥ v, by rw [neg_mulVec, ← mulVec_mulVec]; exact neg_mem (trace_span_of_paired_scalars p N _ (valuation_bound_polynomial_eval.le v)), k⟩
      have symmetric_shear_conjugation : g *ᵥ NormedSpace.exp (ad L ℂ y) *ᵥ (b - g *ᵥ b) = 0 := by
        rw [← valuation_comap_is_equiv (cg y mixed_anticommutator_eq_scaled_delta).exp_left, mulVec_sub, mulVec_mulVec, function_subring_on.1, sub_self, mulVec_zero]
      refine exists_mulVec_eq_zero_iff.1 ⟨NormedSpace.exp (ad L ℂ y) *ᵥ (b - g *ᵥ b), fun k => z (by
        rw [← one_mulVec (b - _), ← mul_eq_one_comm.1 (exp_mul_exp_neg (ad L ℂ y)), ← mulVec_mulVec, k, mulVec_zero]), ?_⟩
      rw [add_assoc, ← smul_mul_assoc, ← add_mul, ← ad_smul_of_comm_ring, ← ad_add_3, ← valuation_bound_polynomial_eval.pow_mul_mem_of_span_mul_le.1 (add_mem u1 (S.smul_mem t (sub_mem m u1))), ← k,
        ← valuation_comap_is_equiv (valuation_bound_polynomial_eval.adjoint_commutator_estimate s (s.sub y mixed_anticommutator_eq_scaled_delta)).exp_left, add_mulVec, symmetric_shear_conjugation, zero_add, ← mulVec_mulVec, sub_mulVec 1 g, symmetric_shear_conjugation, sub_zero, one_mulVec,
        ← SurjectiveParabolicLieEndomorphism.exists_integral_commutator_expansion (map_exp_ad_eq_conj y), mulVec_sub, valuation_comap_is_equiv (cg _ (valuation_bound_polynomial_eval.le _)), h _ (valuation_bound_polynomial_eval.le _) (by
          rw [mulVec_add, valuation_bound_polynomial_eval.pow_mul_mem_of_span_mul_le.1 u1, mulVec_add, triple_sub_one_mul_eq_zero, zero_add, sub_mulVec, one_mulVec, mulVec_sub, ← mulVec_mulVec, ← mulVec_mulVec,
            valuation_bound_polynomial_eval.pow_mul_mem_of_span_mul_le.1 (trace_span_of_paired_scalars p N _ (N _ (valuation_bound_polynomial_eval.le v))), (q _).1]), mulVec_zero, sub_zero, mulVec_zero]))
  rw [add_assoc, ← add_mul, ← ad_add_3, add_sub_cancel] at k
  have symmetric_shear_conjugation := congrArg (g *ᵥ ·) k
  simp only [mulVec_mulVec, mul_add, ← mul_assoc, ← (cg x m).eq, function_subring_on.1, mulVec_zero] at symmetric_shear_conjugation
  rw [mul_assoc, gg, mul_zero, add_zero] at symmetric_shear_conjugation
  rw [add_mulVec, ← mulVec_mulVec, sub_mulVec, symmetric_shear_conjugation, zero_add, sub_zero, one_mulVec] at k
  exact wei_121 ((function_subring_on.pow_mul_mem_of_span_mul_le.1 (r w k)).symm.trans symmetric_shear_conjugation)

variable {D : IsHypersurfacePresentation} {V : RootCorootAxioms D.n}
theorem orthogonal_iff_pairing_vanishes : exists_uniform_bound_of_small_sq_integral (D.exists_common_valuation_denominator V) = PeriodGrowthBounds D.L (exists_uniform_bound_of_small_sq_integral V) := by
  refine le_antisymm (fun x m => mem_period_growth_bounds_iff_ad_mul_vec_eq_zero.2 fun a k => (linear_map_mem_of_span (S := ⊥)).2 (fun y (z : y = 0) => (congrArg _ z).trans (map_zero (rational_to_complex_linear D.n)))
    (commutator_mem_of_ad_mem (W' := ⊥) (fun a k b m => mem_matrix_centralizer_iff.1 m a k) a k x m)) fun x m => mem_cell_iff_scaled_bounds.2 fun φ => mem_matrix_centralizer_iff.2 fun a k =>
      exists_scaled_comparison_maps φ (mem_period_growth_bounds_iff_ad_mul_vec_eq_zero.1 m _ (ex_mem_closed_unit_ball k))
theorem exists_ad_eigenvalue_on_centralizer {a : complex_coordinate_condition D.n ℂ} {X : transform_compatible D.n ℂ} (m : X ∈ hypersurface_bound_of_jacobian D (ad D.L ℂ a)) : ∃ ω, (∀ x, Commute ω (ad D.L ℂ x)) ∧
    ∀ b, ad D.L ℂ a *ᵥ b = 0 → X *ᵥ b = ω *ᵥ b := by
  induction m using Algebra.adjoin_induction with
  | mem X m =>
    obtain rfl | ⟨ω, k, rfl⟩ := m
    · exact ⟨0, fun _ => .zero_left _, fun b k => k.trans (zero_mulVec b).symm⟩
    · refine ⟨_, fun x => (linear_map_mem_of_span (W := ⊤) (S := LinearMap.eqLocus (LinearMap.mulLeft ℂ (com_124 ω) ∘ₗ matrix_to_derivation_polynomial D.L ℂ)
        (LinearMap.mulRight ℂ (com_124 ω) ∘ₗ matrix_to_derivation_polynomial D.L ℂ))).2 (fun x _ => ?_) (mem_cell_iff_scaled_bounds.2 fun _ => trivial), fun _ _ => rfl⟩
      change com_124 ω * ad D.L ℂ _ = ad D.L ℂ _ * com_124 ω
      rw [analytic_domain_of_eval_ne_zero]
      exact (Matrix.map_mul (f := Rat.castHom ℂ)).symm.trans ((congrArg com_124 (k x)).trans (Matrix.map_mul (f := Rat.castHom ℂ)))
  | algebraMap r => exact ⟨_, fun _ => Algebra.commute_algebraMap_left r _, fun _ _ => rfl⟩
  | add X Y _ _ p q =>
    exact p.elim fun ω p => q.elim fun ω' q => ⟨ω + ω', fun x => (p.1 x).add_left (q.1 x), fun b k => by
      rw [add_mulVec, add_mulVec, p.2 b k, q.2 b k]⟩
  | mul X Y _ _ p q =>
    exact p.elim fun ω p => q.elim fun ω' q => ⟨ω * ω', fun x => (p.1 x).mul_left (q.1 x), fun b k => by
      rw [← mulVec_mulVec, ← mulVec_mulVec, q.2 b k, p.2 _ (by rw [← valuation_comap_is_equiv (q.1 a), k, mulVec_zero])]⟩
theorem valuation_of_lie_reduction (lie_normalizer_reduction_1 : F.lie_normalizer_reduction_2) : adjoint_centralizer_inclusions := by
  intro D U y a inu_100 ⟨x, m, r⟩ ⟨N, d, k⟩
  have s := invariant_lie_subalgebra_of_derivation inu_100.1 ((lie_normalizer_reduction_1 D _ y).2 inu_100).2.1.ge
  replace d := ideal_tuple_of_separable_minpoly d
  rw [orthogonal_iff_pairing_vanishes]
  refine ⟨fun b h t p => ?_, fun b h => mem_inf_ad_ker s d (mem_normalizer_iff_1.1 N) (ex_mem_closed_unit_ball m) (fun w z => ?_) fun t p q => h t ⟨p, q⟩⟩
  · obtain ⟨ω, c, e⟩ := exists_ad_eigenvalue_on_centralizer (k t p.1 p.2)
    have o : ∀ b, ad D.L ℂ (ω *ᵥ b) = ω * ad D.L ℂ b := fun b => ext_iff_mulVec.2 fun v => by
      rw [ad_mul_vec_eq_neg_swap, ← valuation_comap_is_equiv (c v), ad_mul_vec_eq_neg_swap v, mulVec_neg, neg_neg, mulVec_mulVec]
    refine s.faithful_killing_representation fun v => pairing_vanishes_of_centralizer (W := ⊤) d (fun _ _ => trivial) (by rw [e b h, ← valuation_comap_is_equiv (c a), h, mulVec_zero])
      (fun v _ q => self_eq_neg.1 ((ad_skew_adjoint t b v).trans (congrArg _ ?_))) v trivial
    rw [killing_pairing_ne_zero, e b h, e v q, dot_killing_mul_vec_eq_trace_2, dot_killing_mul_vec_eq_trace_2, o, o, ← mul_assoc, (c b).eq]
  · rw [← orthogonal_iff_pairing_vanishes]
    refine (linear_map_mem_of_span (W := map_aeval_eq_zero_of_ker_le D U ⊔ D.exists_common_valuation_denominator (map_aeval_eq_zero_of_ker_le D U))).2 (fun v o => ?_) (mem_cell_iff_scaled_bounds.2 fun φ => r _ (exists_scaled_comparison_maps φ z))
    obtain ⟨v, p, c, q, rfl⟩ := Submodule.mem_sup.1 o
    exact (map_add (rational_to_complex_linear D.n) v c).symm ▸ Submodule.add_mem_sup (ex_mem_closed_unit_ball p) (ex_mem_closed_unit_ball q)
theorem minpoly_bound_of_valuation (lie_normalizer_reduction_1 : F.lie_normalizer_reduction_2) (scaled_matrix_product_expansion : valuation_condition_over_number_fields_1) : bounded_product_of_adjoint_comparison := by
  refine fun D U y a inu_100 N sep h => ⟨N, sep, fun b m k => ?_⟩
  have s := invariant_lie_subalgebra_of_derivation inu_100.1 ((lie_normalizer_reduction_1 D _ y).2 inu_100).2.1.ge
  have d := ideal_tuple_of_separable_minpoly sep
  replace N := mem_normalizer_iff_1.1 N
  generalize exists_uniform_bound_of_small_sq_integral (map_aeval_eq_zero_of_ker_le D U) = S at *
  obtain ⟨-, E, e1, e2, spe_100, -⟩ := scaled_matrix_product_expansion D
  have c : ∀ ε ∈ E, ∀ x, Commute ε (ad D.L ℂ x) := fun ε p => ((e1 ε).1 p).2.1
  have c' : ∀ ε ∈ E, ∀ b, ad D.L ℂ a *ᵥ b = 0 → Commute (ε * ad D.L ℂ a) (ε * ad D.L ℂ b) := fun ε p b k =>
    ((Commute.refl ε).mul_right (c ε p b)).mul_left ((c ε p a).symm.mul_right (ad_commute_of_bracket_eq_zero k))
  have o := fun ε p b (m : b ∈ S) k => tendsto_of_flat_valuation_transfer (c' ε p b k) fun z => by
    rw [← mul_smul_comm, ← mul_add, ← ad_smul_of_comm_ring, ← ad_add_3]
    exact h ε ((e1 ε).1 p) _ (S.smul_mem z m)
  obtain ⟨t, t1, t2, matrix_submodule_bound_combined⟩ := exists_ad_jordan_decomposition_1 D.mem b
  have z : ∀ v, ad D.L ℂ b *ᵥ v = 0 → ad D.L ℂ v *ᵥ (b - t) = 0 := fun v q => ad_mul_vec_eq_zero_symm (by
    rw [ad_sub_1, sub_mulVec, q, adjoint_kernel_of_mem_adjoin D.mem t1 q, sub_self])
  obtain ⟨u, u1, mem_subfield_of_algebraic_sequence⟩ := exists_approx_of_decomposition_invariant (z := b - t) s.sub (fun w => s.eq_zero_of_pairing_vanishes_1) fun w q => by
    rw [ad_sub_1, sub_mulVec]; exact sub_mem (s.sub b m w q) (trace_span_of_paired_scalars t1 (s.sub b m) w q)
  obtain rfl := sub_eq_zero.1 (eq_zero_of_central_trace_vanishes s (mem_period_growth_bounds_iff_ad_mul_vec_eq_zero.2 fun w q => ad_mul_vec_eq_zero_symm (mem_subfield_of_algebraic_sequence w q).2) fun v q => by
    rw [killing_pairing_ne_zero, scaled_pairing_comm, mulVec_sub, dotProduct_sub]
    exact sub_eq_zero.2 ((bilinear_form_eq_zero_of_commuting_nilpotent (z v (mem_period_growth_bounds_iff_ad_mul_vec_eq_zero.1 q b m)) matrix_submodule_bound_combined).trans (s.eve_101 v (mem_period_growth_bounds_iff_ad_mul_vec_eq_zero.1 q) u u1).symm))
  have k' := z a (ad_mul_vec_eq_zero_symm k)
  obtain rfl := sub_eq_zero.1 (s.eq_zero_of_pairing_vanishes_1 u1 (pairing_vanishes_of_centralizer d N k' fun v p q => by
    rw [killing_pairing_ne_zero, dot_killing_mul_vec_eq_trace_2, ← one_mul (_ * _), ← e2, Finset.sum_mul, trace_sum]
    refine Finset.sum_eq_zero fun ε r => .trans (congrArg _ ?_) (cont_diff_and_polynomial_of_linear_generators (c' ε r v q).symm (c' ε r _ k').symm
      ((c ε r _).isNilpotent_mul_left matrix_submodule_bound_combined) (o ε r v p q) (by
        rw [← mul_add, ← ad_add_3]; exact o ε r _ (add_mem u1 p) (by rw [mulVec_add, k', q, add_zero])))
    rw [(c ε r _).symm.mul_mul_mul_comm, ((e1 ε).1 r).1]))
  rw [← mul_one (ad D.L ℂ b), ← e2, Finset.mul_sum]
  refine sum_mem fun ε r => ?_
  have i := ((e1 ε).1 r).1
  have g : ε ∈ hypersurface_bound_of_jacobian D (ad D.L ℂ a) := (Submodule.span_le (p := (hypersurface_bound_of_jacobian D (ad D.L ℂ a)).toSubmodule)).2
    (fun _ q => Algebra.subset_adjoin (.inr q)) (spe_100.le (Submodule.subset_span r))
  obtain ⟨M, p, q⟩ := o ε r b m k
  obtain ⟨ψ, f⟩ := exists_bifiltration_of_mem_adjoin p
  have l : ∀ x (μ : ℂ) v, ad D.L ℂ x *ᵥ v = μ • v → (ε * ad D.L ℂ x) *ᵥ ε *ᵥ v = μ • ε *ᵥ v := fun x μ v j => by
    rw [← mulVec_mulVec, ← valuation_comap_is_equiv (c ε r x), mulVec_mulVec _ ε, i, j, mulVec_smul]
  have := matrix_eq_zero_of_commute (M := (ε * ad D.L ℂ b - M) * ε) d t2 (ad_commute_of_bracket_eq_zero k).symm fun μ ν v j j' => by
    rw [← mulVec_mulVec]
    exact nilpotent_mul_vec_eq_zero_of_eigenvector (μ := ν - ψ μ) q (by rw [sub_mulVec, l b ν v j', f μ _ (l a μ v j), sub_smul])
  rw [sub_mul, (c ε r b).eq, mul_assoc, i, sub_eq_zero] at this
  exact this ▸ mul_mem (Algebra.adjoin_le (Set.singleton_subset_iff.2 (mul_mem g (Algebra.subset_adjoin (.inl rfl)))) p) g

end finite_scale_index.integral_polynomial_hypothesis.vector_submodule_of_matrix
