import P.DerivationEmbeddingInvariance_M42459
import P.ExistsIntermediateFieldWithIndepGenera_M79215
set_option autoImplicit false

noncomputable section
namespace CanonicalHeights_1.P.OrderedFamilyIso
open Matrix Filter Topology
open DualLieFrames.T (ThetaTransformationLaw weighted_product_bound)
variable {g : ℕ} {ι G : Type} [Fintype ι] [AddCommGroup G] {Λ : AddSubgroup (Fin g → ℂ)}

omit [Fintype ι] in
theorem proportional_of_torsion (k : Submodule.span ℝ (Λ : Set (Fin g → ℂ)) = ⊤) {A B : (Fin g → ℂ) → ι → ℂ} (dA : Differentiable ℂ A) (h_le_1636 : Differentiable ℂ B) (n : ∀ z, B z ≠ 0)
    (t : ∀ z (m : ℕ), m ≠ 0 → m • z ∈ Λ → ∃ c : ℂ, A z = c • B z)
    (p : ∀ l ∈ Λ, ∀ z, ∃ χ χ' β : ℂ, ‖χ‖ = 1 ∧ ‖χ'‖ = 1 ∧ A (z + l) = (χ * β) • A z ∧ B (z + l) = (χ' * β) • B z) : ∃ c : ℂ, ∀ z, A z = c • B z := by
  obtain ⟨⟨C, c1, c2⟩, de⟩ := NaturalScalarFamilyCondition.exists_kernel_vector_or_bounded_multiplier k
  have a := differentiable_pi.1 dA
  have b := differentiable_pi.1 h_le_1636
  have m768693 : ∀ i j z, A z i * B z j = A z j * B z i := fun i j => congrFun (Continuous.ext_on de ((a i).continuous.mul (b j).continuous)
    ((a j).continuous.mul (b i).continuous) fun z ⟨m, m0, h⟩ => by
      obtain ⟨c, e⟩ := t z m m0 h
      simp only [e, Pi.smul_apply, smul_eq_mul]
      ring)
  choose j hj using fun z => Function.ne_iff.1 (n z)
  obtain ⟨c, e⟩ : ∃ c : (Fin g → ℂ) → ℂ, ∀ z i, A z i = c z * B z i :=
    ⟨fun z => A z (j z) / B z (j z), fun z i => by rw [div_mul_eq_mul_div, eq_div_iff (hj z), m768693]⟩
  have bounded_polynomial_projection : Differentiable ℂ c := fun z => (((a (j z)) z).mul (((b (j z)) z).inv (hj z))).congr_of_eventuallyEq
    (((b (j z)).continuous.continuousAt.eventually_ne (hj z)).mono fun y o => ((mul_inv_eq_iff_eq_mul₀ o).2 (e y _)).symm)
  have pc : ∀ l ∈ Λ, ∀ z, ‖c (z + l)‖ = ‖c z‖ := fun l m z => by
    obtain ⟨χ, χ', β, h1, h2, h3, h4⟩ := p l m z
    have h_ne_zero_720 : β ≠ 0 := fun o => n (z + l) (by rw [h4, o, mul_zero, zero_smul])
    have h5 := e (z + l) (j z)
    rw [h3, h4, Pi.smul_apply, Pi.smul_apply, e z, smul_eq_mul, smul_eq_mul] at h5
    have abv_100 : c (z + l) * χ' = c z * χ := mul_right_cancel₀ (mul_ne_zero h_ne_zero_720 (hj z)) (by linear_combination -h5)
    simpa [h1, h2] using congrArg norm abv_100
  obtain ⟨K, hK⟩ := c1.exists_bound_of_continuousOn bounded_polynomial_projection.continuous.continuousOn
  have norm_sq_mul_pow_le_sum_of_squares : Bornology.IsBounded (Set.range c) := isBounded_iff_forall_norm_le.2 ⟨K, by
    rintro _ ⟨z, rfl⟩
    obtain ⟨w, m, o⟩ := c2 z
    rw [← add_sub_cancel w z, pc _ o]
    exact hK w m⟩
  exact ⟨c 0, fun z => funext fun i => (e z i).trans (by rw [bounded_polynomial_projection.apply_eq_apply_of_bounded norm_sq_mul_pow_le_sum_of_squares z 0]; rfl)⟩

theorem aeval_preserves_congruence {k : Type} [Field k] (e : k →+* ℂ) (M : Matrix ι ι k) (y : ι → k) : M.map e *ᵥ (e ∘ y) = e ∘ (M *ᵥ y) :=
  funext fun i => (RingHom.map_mulVec e M y i).symm

omit [Fintype ι] in
theorem cont_diff_at_smul_fderiv_apply {k : Type} [Field k] (e : k →+* ℂ) (c : k) (y : ι → k) : e ∘ (c • y) = e c • (e ∘ y) := funext fun i => map_mul e c (y i)

theorem mollify_support_and_fderiv (M : Matrix ι ι ℂ) {f : (Fin g → ℂ) → ι → ℂ} (h : Differentiable ℂ f) : Differentiable ℂ fun z => M *ᵥ f z :=
  (LinearMap.toContinuousLinearMap M.mulVecLin).differentiable.comp h

theorem exists_matrix_descent {k : Type} [Field k] (e : k →+* ℂ) (M : Matrix ι ι ℂ) {w : ℂ} (h : w ≠ 0) : ∃ (r : ℂ → k) (N : Matrix ι ι k), r w = 1 ∧
    ∀ (x y : ι → k) (c : ℂ), M *ᵥ (e ∘ x) = c • (e ∘ y) → N *ᵥ x = r c • y := by
  let _ := e.toAlgebra
  obtain ⟨r, hr⟩ := Module.Projective.exists_dual_eq_one k h
  have q : ∀ (a : ℂ) (b : k), r (a * e b) = r a * b := fun a b => by
    rw [mul_comm, mul_comm (r a)]
    exact r.map_smul b a
  refine ⟨r, M.map r, hr, fun x y c o => funext fun i => ?_⟩
  simpa only [mulVec, dotProduct, map_sum, Function.comp_apply, q, Pi.smul_apply, smul_eq_mul, map_apply] using congrArg r (congrFun o i)

variable {e : Q →+* ℂ} {u : AddSubgroup ((Fin g → ℂ) × G)} {H : Matrix (Fin g) (Fin g) ℂ} {ϑ : (Fin g → ℂ) → ι → ℂ} {x : G → ι → Q}

theorem exists_bounded_eliminant_of_invariant_family (b : Base Λ u) (aeval_mem_span_of_quotient_span : ThetaTransformationLaw Λ H ϑ) (n : ∀ z, ϑ z ≠ 0) (v : ∀ z a, (z, a) ∈ u → ∃ c : ℂ, ϑ z = c • (e ∘ x a)) (J : Matrix ι ι Q)
    (derivation_coordinate_eq_sum : ∀ a, HomogeneousEliminationData (x (-a)) (J *ᵥ x a)) (deriv_eq_sub_base_value : ∀ a, 2 • a = 0 → J *ᵥ x a = x a) :
    ∀ l ∈ Λ, ∀ z, ϑ (z + l) = Complex.exp (Real.pi * (weighted_product_bound H z l + weighted_product_bound H l l / 2)) • ϑ z := by
  obtain ⟨c, h⟩ := proportional_of_torsion b.exists_kernel_vector_or_bounded_multiplier.2 (mollify_support_and_fderiv (J.map e) aeval_mem_span_of_quotient_span.diff) (B := fun z => ϑ (-z)) (aeval_mem_span_of_quotient_span.diff.comp differentiable_id.neg) (fun z => n _) (fun z m m0 o => by
    obtain ⟨a, p⟩ := b.tor z m m0 o
    obtain ⟨c1, e1⟩ := v z a p
    obtain ⟨c2, e2⟩ := v (-z) (-a) (neg_mem p)
    obtain ⟨curve_point_vanishing_of_fiber_hypotheses, -, spe_100⟩ := derivation_coordinate_eq_sum a
    rw [spe_100, cont_diff_at_smul_fderiv_apply, smul_smul] at e2
    have c0 : c2 * e curve_point_vanishing_of_fiber_hypotheses ≠ 0 := fun o => n (-z) (by rw [e2, o, zero_smul])
    exact ⟨c1 / (c2 * e curve_point_vanishing_of_fiber_hypotheses), by rw [e1, e2, mulVec_smul, aeval_preserves_congruence, smul_smul, div_mul_cancel₀ _ c0]⟩) fun l m z => by
      obtain ⟨χ, h1, h2⟩ := aeval_mem_span_of_quotient_span.eve_101 l m
      obtain ⟨χ', h3, h4⟩ := aeval_mem_span_of_quotient_span.eve_101 (-l) (neg_mem m)
      refine ⟨χ, χ', _, h1, h3, by rw [h2, mulVec_smul], ?_⟩
      rw [neg_add, h4]
      simp [weighted_product_bound, mulVec_neg]
  have f : ∀ z, 2 • z ∈ Λ → ϑ z = c • ϑ (-z) := fun z o => by
    obtain ⟨a, p⟩ := b.tor z 2 two_ne_zero o
    obtain ⟨c1, e1⟩ := v z a p
    have q := sub_mem (nsmul_mem p 2) ((b.ker.1 _).2 o)
    rw [Prod.smul_mk, Prod.mk_sub_mk, sub_self, sub_zero] at q
    rw [← h, e1, mulVec_smul, aeval_preserves_congruence, deriv_eq_sub_base_value a (b.ker.2 _ q)]
  have c1 : (1 : ℂ) = c := smul_left_injective ℂ (n 0) (by simpa using f 0 (by simp))
  intro l m z
  obtain ⟨χ, -, h2⟩ := aeval_mem_span_of_quotient_span.eve_101 l m
  obtain ⟨w, rfl⟩ : ∃ w, l = w + w := ⟨(1 / 2 : ℂ) • l, by rw [← add_smul, add_halves, one_smul]⟩
  have h3 := h2 (-w)
  have h4 : weighted_product_bound H (-w) (w + w) + weighted_product_bound H (w + w) (w + w) / 2 = 0 := by
    simp only [weighted_product_bound, mulVec_neg, mulVec_add, dotProduct_neg, dotProduct_add]
    ring
  rw [h4, mul_zero, Complex.exp_zero, mul_one, neg_add_cancel_left, f w (by rwa [two_nsmul])] at h3
  rw [h2, ← smul_left_injective ℂ (n _) h3, ← c1, one_mul]

theorem polynomial_expression_bound_map_of_monomials (b : Base Λ u) (aeval_mem_span_of_quotient_span : ThetaTransformationLaw Λ H ϑ) (n : ∀ z, ϑ z ≠ 0) (v : ∀ z a, (z, a) ∈ u → ∃ c : ℂ, ϑ z = c • (e ∘ x a)) {B : (Fin g → ℂ) → ι → ℂ} {y : G → ι → Q}
    (h_le_1636 : Differentiable ℂ B) (n' : ∀ z, B z ≠ 0) (v' : ∀ z a, (z, a) ∈ u → ∃ c : ℂ, B z = c • (e ∘ y a)) (M : Matrix ι ι ℂ) (h : ∀ z, B z = M *ᵥ ϑ z) :
    ∃ N : Matrix ι ι Q, ∀ a, HomogeneousEliminationData (y a) (N *ᵥ x a) := by
  have k : ∀ a, ∃ κ : ℂ, κ ≠ 0 ∧ M *ᵥ (e ∘ x a) = κ • (e ∘ y a) := fun a => by
    obtain ⟨z, p⟩ := b.exists_theta_mem_mul_with_smul_identity a
    obtain ⟨c1, e1⟩ := v z a p
    obtain ⟨c2, e2⟩ := v' z a p
    have def_101 : c1 ≠ 0 := fun o => n z (by rw [e1, o, zero_smul])
    have ist_100 : c2 ≠ 0 := fun o => n' z (by rw [e2, o, zero_smul])
    exact ⟨c1⁻¹ * c2, mul_ne_zero (inv_ne_zero def_101) ist_100, by rw [mul_smul, ← e2, h, e1, mulVec_smul, inv_smul_smul₀ def_101]⟩
  choose κ h_ne_zero_319 hκ using k
  obtain ⟨r, N, r1, r2⟩ := exists_matrix_descent e M (h_ne_zero_319 0)
  have q : ∀ z a, (z, a) ∈ u → N.map e *ᵥ ϑ z = (e (r (κ a)) / κ a) • B z := fun z a p => by
    obtain ⟨c1, e1⟩ := v z a p
    rw [h, e1, mulVec_smul, mulVec_smul, aeval_preserves_congruence, r2 _ _ _ (hκ a), cont_diff_at_smul_fderiv_apply, hκ, smul_comm _ c1, smul_smul _ (κ a), div_mul_cancel₀ _ (h_ne_zero_319 a)]
  obtain ⟨c, hc⟩ := proportional_of_torsion b.exists_kernel_vector_or_bounded_multiplier.2 (mollify_support_and_fderiv (N.map e) aeval_mem_span_of_quotient_span.diff) h_le_1636 n' (fun z m m0 o => (b.tor z m m0 o).elim fun a p => ⟨_, q z a p⟩) fun l m z => by
    obtain ⟨χ, h1, h2⟩ := aeval_mem_span_of_quotient_span.eve_101 l m
    exact ⟨χ, χ, _, h1, h1, by rw [h2, mulVec_smul], by rw [h, h, h2, mulVec_smul]⟩
  have w : ∀ a, e (r (κ a)) / κ a = c := fun a => (b.exists_theta_mem_mul_with_smul_identity a).elim fun z p => smul_left_injective ℂ (n' z) ((q z a p).symm.trans (hc z))
  refine ⟨N, fun a => ?_⟩
  have o : r (κ a) ≠ 0 := fun o => by
    have := (w 0).trans (w a).symm
    rw [r1, o, map_one, map_zero, zero_div] at this
    exact one_div_ne_zero (h_ne_zero_319 0) this
  exact ⟨(r (κ a))⁻¹, inv_ne_zero o, by rw [r2 _ _ _ (hκ a), inv_smul_smul₀ o]⟩

theorem exists_homogeneous_of_bounded_polynomial {g' : ℕ} (H : Matrix (Fin g') (Fin g') ℂ) (N : Matrix (Fin g') (Fin g) ℂ) (z y : Fin g → ℂ) : weighted_product_bound (Nᴴ * H * N) z y = weighted_product_bound H (N *ᵥ z) (N *ᵥ y) := by
  rw [weighted_product_bound, weighted_product_bound, star_mulVec, ← dotProduct_mulVec, mulVec_mulVec, mulVec_mulVec]

theorem abs_val_form_le {g' : ℕ} (N : Matrix (Fin g') (Fin g) ℂ) {f : (Fin g' → ℂ) → ι → ℂ} (h : Differentiable ℂ f) : Differentiable ℂ fun z => f (N *ᵥ z) :=
  h.comp (LinearMap.toContinuousLinearMap N.mulVecLin).differentiable

theorem sta_101 {g' : ℕ} {Λ' : AddSubgroup (Fin g' → ℂ)} {u' : AddSubgroup ((Fin g' → ℂ) × G)} (b : Base Λ' u') {z : Fin g' → ℂ} {a a' : G} (p : (z, a) ∈ u')
    (q : (z, a') ∈ u') : a = a' :=
  sub_eq_zero.1 (b.ker.2 _ (by simpa using sub_mem p q))

theorem stabilizer_realization_eq_on {h h' : G → ℝ} (Γ : AddSubgroup G) (o : ∀ a ∈ Γ, h a = h' a) : ∀ a ∈ Γ, exists_ring_realization_of_stabilizer h a = exists_ring_realization_of_stabilizer h' a := fun a m => by
  simp only [exists_ring_realization_of_stabilizer, o _ (nsmul_mem m _)]

end CanonicalHeights_1.P.OrderedFamilyIso
