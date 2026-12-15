import P.ContDiffClmApplyOfContDiff_M80173
import P.ExistsLatticeReprOfMem_M83603
import P.TangentMinorCrossIdentity_M68913
import P.ConjugatePeriodLattice_M35184

namespace PlaneCurveParametrizationData.J

open Matrix int_106 DualLieFrames DualLieFrames.T is_dependent_over_set ComplexArithmetic.K Filter Topology
open scoped ComplexOrder
variable {g : ℕ} {Ω H : Matrix (Fin g) (Fin g) ℂ} {Λ : AddSubgroup (Fin g → ℂ)} {σ : RingAut ℂ} {M : Equ_100}
  {e : Alg_100 →+* ℂ} {A : Type} [AddCommGroup A] {K : AddSubgroup (V (Fin g))}
  {G : AddSubgroup ((Fin g → ℂ) × V (Fin g))}

open SmoothMorphisms in
theorem ConjugatePeriodLattice.exists_hermitian_quadratic_potential (h : ConjugatePeriodLattice Ω σ Λ K G) : ∃ (H : Matrix (Fin g) (Fin g) ℂ) (ϑ : _), ThetaTransformationLaw Λ H ϑ ∧
    (∀ l ∈ Λ, ∀ z, ϑ (z + l) = Complex.exp (Real.pi * (weighted_product_bound H z l + weighted_product_bound H l l / 2)) • ϑ z) ∧
    (∀ z a, (z, a) ∈ G → ∃ c : ℂ, (fun b => σ (exi_110 4 Ω a b)) = c • ϑ z) ∧
    ∀ n : ℕ, n ≠ 0 → ∃ (U : V (Fin g) →ₗ[ℝ] Fin g → ℂ) (d : ℂ), ∀ a, n • a ∈ K → (U a, a) ∈ G ∧
      (fun b => σ (exi_110 4 Ω a b)) = (d * Complex.exp (-(Real.pi / 2) * weighted_product_bound H (U a) (U a))) • ϑ (U a) ∧
      ∀ b, n • b ∈ K → σ (ex (16 * sym a b)) = ex (weighted_product_bound H (U a) (U b)).im := by
  classical
  obtain ⟨P, -⟩ := h.sg.exists_continuous_linear_equiv_uniformization
  let P' : V (Fin g) →+ Fin g → ℂ := P.toLinearEquiv.toLinearMap.toAddMonoidHom
  let Γ : AddSubgroup (V (Fin g) × V (Fin g)) :=
    G.comap ((P'.comp (AddMonoidHom.snd _ _)).prod (AddMonoidHom.fst _ _))
  let L := Λ.comap P'
  have exi_136 : ∀ {a a'}, (P a', a) ∈ G ↔ (a, a') ∈ Γ := Iff.rfl
  have def_101 : ∀ a, ∃ a', (a, a') ∈ Γ := fun a => by
    obtain ⟨z, hz⟩ := h.right a
    obtain ⟨a', rfl⟩ := P.surjective z
    exact ⟨a', hz⟩
  have ist_100 : ∀ a', ∃ γ : Γ, γ.1.2 = a' := fun a => (h.left (P a)).elim fun b k => ⟨⟨(b, a), k⟩, rfl⟩
  have exists_bounded_integer_kernel_generators : ∀ γ : Γ, γ.1.1 ∈ K ↔ γ.1.2 ∈ L := fun γ => by
    have k : (P γ.1.2, γ.1.1) ∈ G := γ.2
    exact ⟨fun e => (h.fst (P γ.1.2)).1 (by simpa using sub_mem k ((h.snd _).2 e)),
      fun e => (h.snd _).1 (by simpa using sub_mem k ((h.fst (P γ.1.2)).2 e))⟩
  have determinant_product_equations_of_fintype : ∀ l, l ∈ L → ((0, l) : _ × _) ∈ Γ := fun l hl => (h.fst _).2 hl
  have lt := h.exists_kernel_vector_or_bounded_multiplier
  have x0 : ∀ a, (fun b => σ (exi_110 4 Ω a b)) ≠ 0 := fun a e =>
    (bihomogeneous_addition_of_orbit_approximation h.sg).ne a (funext fun b => by simpa using congrFun e b)
  let R : Set (Fin g → ℂ) → ((Fin g → ℂ) → FiniteRelationWitnesses (Fin g) 4 → ℂ) → Prop := fun W q =>
    IsOpen W ∧ DifferentiableOn ℂ q W ∧ ∀ γ : Γ, P γ.1.2 ∈ W →
      ∃ c : ℂ, (fun b => σ (exi_110 4 Ω γ.1.1 b)) = c • q (P γ.1.2)
  have tendsto_inv_pow_at_top_zero : ∀ W q, R W q → ∀ z ∈ W, q z ≠ 0 := fun W q k z hz e => by
    obtain ⟨a, rfl⟩ := P.surjective z
    obtain ⟨γ, rfl⟩ := ist_100 a
    obtain ⟨c, hc⟩ := k.2.2 γ hz
    exact x0 _ (by rw [hc, e, smul_zero])
  have matrix_reduction_of_auxiliary_bounds : LocalProjectiveCoordinates Λ R := by
    refine ⟨fun x => ?_, fun W q k => ⟨k.1, k.2.1, fun z hz => Eventually.frequently
      (mem_of_superset (k.1.mem_nhds hz) (tendsto_inv_pow_at_top_zero W q k))⟩, fun W q W' q' k k' => ?_, ?_⟩
    · obtain ⟨q, hq⟩ := h.integral_of_derivation_valuation_bounds x
      obtain ⟨W, tez_100, twm_100, analytic_tensor_entry⟩ := eventually_nhds_iff.1 hq
      exact ⟨W, q, analytic_tensor_entry, twm_100, fun z hz => (tez_100 z hz).1.differentiableWithinAt, fun γ hz =>
        (tez_100 _ hz).2 _ (exi_136.2 γ.2)⟩
    · have : ∀ z ∈ W ∩ W', ∃ c : ℂ, q' z = c • q z := fun z hz => by
        obtain ⟨a, rfl⟩ := P.surjective z
        obtain ⟨γ, rfl⟩ := ist_100 a
        obtain ⟨c, hc⟩ := k.2.2 γ hz.1
        obtain ⟨c', hc'⟩ := k'.2.2 γ hz.2
        have n : c' ≠ 0 := fun e => x0 _ (by rw [hc', e, zero_smul])
        exact ⟨c'⁻¹ * c, by rw [mul_smul, ← hc, hc', inv_smul_smul₀ n]⟩
      choose! c hc using this
      exact ⟨c, tangent_minor_cross_identity (differentiableOn_pi.1 (k'.2.1.mono Set.inter_subset_right))
        (differentiableOn_pi.1 (k.2.1.mono Set.inter_subset_left))
        (fun z hz => tendsto_inv_pow_at_top_zero W q k z hz.1) hc, hc⟩
    · intro l hl W q k
      obtain ⟨l, rfl⟩ := P.surjective l
      refine ⟨k.1.preimage (by fun_prop), k.2.1.comp (by fun_prop) fun _ hz => hz, fun γ hz => ?_⟩
      have e : P (γ + ⟨_, determinant_product_equations_of_fintype l hl⟩ : Γ).1.2 = P γ.1.2 + P l := map_add P _ _
      obtain ⟨c, hc⟩ := k.2.2 (γ + ⟨_, determinant_product_equations_of_fintype l hl⟩) (e ▸ hz)
      rw [e] at hc
      exact ⟨c, by simpa using hc⟩
  obtain ⟨H, ϑ, aeval_mem_span_of_quotient_span, theta_pos_1⟩ := matrix_reduction_of_auxiliary_bounds.exists_aeval_compatible_specialization lt
  let η : V (Fin g) → ℂ := fun a => Complex.exp (-(Real.pi / 2) * weighted_product_bound H (P a) (P a))
  have : ∀ γ : Γ, ∃ c : ℂ, (fun b => σ (exi_110 4 Ω γ.1.1 b)) = c • η γ.1.2 • ϑ (P γ.1.2) := fun γ => by
    obtain ⟨W, q, tez_100, twm_100⟩ := matrix_reduction_of_auxiliary_bounds.ex (P γ.1.2)
    obtain ⟨c, hc⟩ := twm_100.2.2 γ tez_100
    obtain ⟨d, d0, hd⟩ := theta_pos_1 W q twm_100 _ tez_100
    exact ⟨c * d⁻¹ * (η _)⁻¹, by
      rw [hc, hd, mul_smul, mul_smul, inv_smul_smul₀ (Complex.exp_ne_zero _), inv_smul_smul₀ d0]⟩
  choose c hc using this
  have c0 : ∀ γ, c γ ≠ 0 := fun γ e => x0 _ (by rw [hc, e, zero_smul])
  have t0 : ∀ z, ϑ z ≠ 0 := fun z e => by
    obtain ⟨a, rfl⟩ := P.surjective z
    obtain ⟨γ, rfl⟩ := ist_100 a
    exact x0 _ (by rw [hc, e, smul_zero, smul_zero])
  have frame_residual : ∀ a, η a • ϑ (P a) ≠ 0 := fun a => smul_ne_zero (Complex.exp_ne_zero _) (t0 _)
  let A : LinearMap.BilinForm ℝ (V (Fin g)) := LinearMap.mk₂ ℝ (fun a b => (weighted_product_bound H (P a) (P b)).im)
    (fun _ _ _ => by simp [weighted_product_bound, mulVec_add]) (fun _ _ _ => by simp [weighted_product_bound, mulVec_smul])
    (fun _ _ _ => by simp [weighted_product_bound]) fun _ _ _ => by simp [weighted_product_bound]
  have a1 : ∀ a b, A a b = -A b a := fun a b => by
    change (weighted_product_bound H _ _).im = -(weighted_product_bound H _ _).im
    rw [hermitian_pairing_swap_2 aeval_mem_span_of_quotient_span.norm_pairing_le_of_orthogonal, Complex.conj_im]
  have a2 : ∀ a, A a a = 0 := fun a => by linarith [a1 a a]
  have valuation_bound_polynomial_eval : ∀ l, l ∈ L → ∃ χ : ℂ, (‖χ‖ = 1 ∧ ∀ z, ϑ (z + P l) =
      (χ * Complex.exp (Real.pi * (weighted_product_bound H z (P l) + weighted_product_bound H (P l) (P l) / 2))) • ϑ z) ∧ ∀ a,
      η (a + l) • ϑ (P (a + l)) = (χ * ex (A a l)) • η a • ϑ (P a) := fun l hl => by
    obtain ⟨χ, h1, h2⟩ := aeval_mem_span_of_quotient_span.eve_101 (P l) hl
    refine ⟨χ, ⟨h1, h2⟩, fun a => ?_⟩
    simp only [η, map_add, h2, smul_smul, ex]
    congr 1
    rw [mul_left_comm, mul_assoc, ← Complex.exp_add, ← Complex.exp_add, real_weighted_product_add,
      hermitian_pairing_swap_2 aeval_mem_span_of_quotient_span.norm_pairing_le_of_orthogonal (P a) (P l)]
    congr 2
    have := Complex.sub_conj (weighted_product_bound H (P a) (P l))
    push_cast at this
    change _ = _ * ((weighted_product_bound H (P a) (P l)).im : ℂ) + _
    linear_combination (Real.pi / 2 : ℂ) * this
  have cp : ∀ γ l : Γ, l.1.2 ∈ L → ∀ χ : ℂ, (∀ a, η (a + l.1.2) • ϑ (P (a + l.1.2)) =
      (χ * ex (A a l.1.2)) • η a • ϑ (P a)) →
      c (γ + l) * (χ * ex (A γ.1.2 l.1.2)) = σ (ex (16 * sym γ.1.1 l.1.1)) * c γ :=
    fun γ l hl χ k => by
      obtain ⟨n, hn⟩ := exists_lattice_repr_of_mem (h.le.1 ((exists_bounded_integer_kernel_generators l).2 hl))
      have e := hc (γ + l)
      simp only [AddSubgroup.coe_add, Prod.fst_add, Prod.snd_add] at e
      rw [k, hn, h.sg.even_theta_lattice_translate (by decide), ← hn] at e
      refine smul_left_injective ℂ (frame_residual γ.1.2) ?_
      funext b
      have e1 := congrFun e b
      have e2 := congrFun (hc γ) b
      simp only [Pi.smul_apply, smul_eq_mul, map_mul] at e1 e2 ⊢
      rw [e2, show ((4 : ℕ) : ℂ) ^ 2 = 16 by norm_num] at e1
      linear_combination -e1
  have not_countable_image_ball : ∀ (γ : Γ) l (hl : l ∈ L), ‖c (γ + ⟨_, determinant_product_equations_of_fintype l hl⟩)‖ = ‖c γ‖ := fun γ l hl => by
    obtain ⟨χ, ⟨h1, -⟩, h2⟩ := valuation_bound_polynomial_eval l hl
    have := congrArg norm (cp γ ⟨_, determinant_product_equations_of_fintype l hl⟩ hl χ h2)
    simpa [h1, sym, ex, Complex.norm_exp] using this
  choose Q bracket_quadratic_form_le definable_formula_exists_arrays using fun i : FiniteRelationWitnesses (Fin g) 4 × FiniteRelationWitnesses (Fin g) 4 => (bihomogeneous_addition_of_orbit_approximation h.sg).law i.1 i.2 default
  let p : (Fin g → ℂ) × (Fin g → ℂ) → _ → ℂ := fun z i =>
    (Q i).eval₂ (σ : ℂ →+* ℂ) (Sum.elim (ϑ z.1) (ϑ z.2))
  let q : (Fin g → ℂ) × (Fin g → ℂ) → FiniteRelationWitnesses (Fin g) 4 × FiniteRelationWitnesses (Fin g) 4 → ℂ := fun z i =>
    ϑ (z.1 + z.2) i.1 * ϑ (z.1 - z.2) i.2
  have q0 : ∀ z, q z ≠ 0 := fun z e => by
    obtain ⟨i, hi⟩ := Function.ne_iff.1 (t0 (z.1 + z.2))
    obtain ⟨i', hi'⟩ := Function.ne_iff.1 (t0 (z.1 - z.2))
    exact mul_ne_zero hi hi' (congrFun e (i, i'))
  have law : ∀ γ δ : Γ, p (P γ.1.2, P δ.1.2) =
      (c (γ + δ) * c (γ - δ) / (c γ ^ 2 * c δ ^ 2)) • q (P γ.1.2, P δ.1.2) := fun γ δ => by
    funext i
    have e := congrArg σ ((definable_formula_exists_arrays i γ.1.1 δ.1.1).trans
      ((congrArg (_ * ·) (Fin.prod_univ_zero _)).trans (mul_one _)))
    have e1 := congrFun (hc (γ + δ)) i.1
    have e2 := congrFun (hc (γ - δ)) i.2
    have spe_100 : η (γ.1.2 + δ.1.2) * η (γ.1.2 - δ.1.2) = η γ.1.2 ^ 2 * η δ.1.2 ^ 2 := by
      simp only [η, pow_two, ← Complex.exp_add, map_add, sub_eq_add_neg, map_neg, real_weighted_product_add]
      congr 1
      simp only [weighted_product_bound, star_neg, mulVec_neg, neg_dotProduct, dotProduct_neg]
      ring
    simp only [AddSubgroup.coe_add, AddSubgroup.coe_sub, Prod.fst_add, Prod.snd_add, Prod.fst_sub,
      Prod.snd_sub, Pi.smul_apply, smul_eq_mul, map_add P, map_sub P] at e1 e2
    rw [map_mul, e1, e2,
      ← MvPolynomial.eval₂_id, ← RingHom.coe_coe, MvPolynomial.eval₂_comp_left, RingHom.comp_id,
      Sum.comp_elim,
      show (σ : ℂ →+* ℂ) ∘ exi_110 4 Ω γ.1.1 = _ from hc γ, show (σ : ℂ →+* ℂ) ∘ exi_110 4 Ω δ.1.1 = _ from hc δ,
      eval_bihomogeneous_smul_3 (bracket_quadratic_form_le i), eval_bihomogeneous_smul_3 (bracket_quadratic_form_le i)] at e
    rw [Pi.smul_apply, smul_eq_mul, div_mul_eq_mul_div,
      eq_div_iff (mul_ne_zero (pow_ne_zero 2 (c0 γ)) (pow_ne_zero 2 (c0 δ)))]
    refine mul_left_cancel₀ (mul_ne_zero (pow_ne_zero 2 (Complex.exp_ne_zero _))
      (pow_ne_zero 2 (Complex.exp_ne_zero _)) : η γ.1.2 ^ 2 * η δ.1.2 ^ 2 ≠ 0) ?_
    simp only [p, q]
    linear_combination e + c (γ + δ) * c (γ - δ) * ϑ (P γ.1.2 + P δ.1.2) i.1 *
      ϑ (P γ.1.2 - P δ.1.2) i.2 * spe_100
  have : ∀ z, ∃ ν : ℂ, p z = ν • q z := fun ⟨z, z'⟩ => by
    obtain ⟨a, rfl⟩ := P.surjective z
    obtain ⟨b, rfl⟩ := P.surjective z'
    obtain ⟨γ, rfl⟩ := ist_100 a
    obtain ⟨δ, rfl⟩ := ist_100 b
    exact ⟨_, law γ δ⟩
  choose ν hν using this
  have n1 : ∀ γ δ : Γ, ν (P γ.1.2, P δ.1.2) = c (γ + δ) * c (γ - δ) / (c γ ^ 2 * c δ ^ 2) :=
    fun γ δ => smul_left_injective ℂ (q0 _) ((hν _).symm.trans (law γ δ))
  have total_degree_aeval_le_sq := differentiable_pi.1 aeval_mem_span_of_quotient_span.diff
  have power_growth_estimate_of_le_pow : Differentiable ℂ ν := differentiableOn_univ.1 (tangent_minor_cross_identity (p := p) (q := q)
    (fun i => (evaluation_of_pole_order_neg_one _ (fun k => by
      rcases k with k | k
      exacts [(total_degree_aeval_le_sq k).comp differentiable_fst, (total_degree_aeval_le_sq k).comp differentiable_snd]) _).differentiableOn)
    (fun i => (((total_degree_aeval_le_sq i.1).comp (differentiable_fst.add differentiable_snd)).mul
      ((total_degree_aeval_le_sq i.2).comp (differentiable_fst.sub differentiable_snd))).differentiableOn)
    (fun z _ => q0 z) fun z _ => hν z)
  have polynomial_bound_by_sixth_power : Bornology.IsBounded (Set.range ν) := by
    obtain ⟨m, hm⟩ := exists_bounded_lattice_representatives lt
    obtain ⟨C, hC⟩ := (((isCompact_closedBall (0 : Fin g → ℂ) m).prod
      (isCompact_closedBall (0 : Fin g → ℂ) m)).image power_growth_estimate_of_le_pow.continuous).isBounded.exists_norm_le
    have red : ∀ a : V (Fin g), ∃ (γ : Γ) (l : _) (_ : l ∈ L),
        P γ.1.2 ∈ Metric.closedBall 0 m ∧ a = γ.1.2 + l := fun a => by
      obtain ⟨l, h1, h2⟩ := hm (P a)
      obtain ⟨l, rfl⟩ := P.surjective l
      obtain ⟨γ, hγ⟩ := ist_100 (a + l)
      exact ⟨γ, -l, neg_mem (show l ∈ L from h1), by rwa [hγ, map_add],
        by rw [hγ, add_neg_cancel_right]⟩
    refine isBounded_iff_forall_norm_le.2 ⟨C, ?_⟩
    rintro _ ⟨⟨z, z'⟩, rfl⟩
    obtain ⟨a, rfl⟩ := P.surjective z
    obtain ⟨b, rfl⟩ := P.surjective z'
    obtain ⟨γ, l, hl, g1, rfl⟩ := red a
    obtain ⟨δ, l', hl', g2, rfl⟩ := red b
    refine le_of_eq_of_le ?_ (hC _ ⟨(P γ.1.2, P δ.1.2), ⟨g1, g2⟩, rfl⟩)
    refine (congrArg norm (n1 (γ + ⟨_, determinant_product_equations_of_fintype l hl⟩) (δ + ⟨_, determinant_product_equations_of_fintype l' hl'⟩))).trans
      (Eq.trans ?_ (congrArg norm (n1 γ δ)).symm)
    have s1 := not_countable_image_ball (γ + δ) (l + l') (add_mem hl hl')
    have s2 := not_countable_image_ball (γ - δ) (l - l') (sub_mem hl hl')
    rw [add_add_add_comm, add_sub_add_comm, norm_div, norm_div, norm_mul, norm_mul, norm_mul,
      norm_mul, norm_pow, norm_pow, norm_pow, norm_pow, not_countable_image_ball γ l hl, not_countable_image_ball δ l' hl', ← s1, ← s2]
    refine congrArg₂ (fun x y : Γ => ‖c (γ + δ + x)‖ * ‖c (γ - δ + y)‖ / _) ?_ ?_ <;>
      exact Subtype.ext (Prod.ext (by simp) rfl)
  have par : ∀ γ δ, c (γ + δ) * c (γ - δ) * c 0 ^ 2 = c γ ^ 2 * c δ ^ 2 := fun γ δ => by
    have e := (n1 γ δ).symm.trans ((power_growth_estimate_of_le_pow.apply_eq_apply_of_bounded polynomial_bound_by_sixth_power _ _).trans (n1 0 0))
    rw [add_zero, sub_zero, div_eq_div_iff (mul_ne_zero (pow_ne_zero 2 (c0 _)) (pow_ne_zero 2 (c0 _)))
      (mul_ne_zero (pow_ne_zero 2 (c0 _)) (pow_ne_zero 2 (c0 _)))] at e
    exact mul_right_cancel₀ (pow_ne_zero 2 (c0 0)) (by linear_combination e)
  have pe' : ∀ l, l ∈ L → (∀ z, ϑ (z + P l) =
      Complex.exp (Real.pi * (weighted_product_bound H z (P l) + weighted_product_bound H (P l) (P l) / 2)) • ϑ z) ∧
      ∀ a, η (a + l) • ϑ (P (a + l)) = ex (A a l) • η a • ϑ (P a) :=
    fun l hl => by
      obtain ⟨χ, ⟨-, h1⟩, h2⟩ := valuation_bound_polynomial_eval l hl
      obtain ⟨γ, hγ⟩ := ist_100 ((2⁻¹ : ℝ) • l)
      obtain rfl : l = (γ + γ).1.2 := by
        change l = γ.1.2 + γ.1.2
        rw [hγ]
        module
      have e := cp (-γ) (γ + γ) hl χ h2
      rw [neg_add_cancel_left, exists_even_dot_product c0 par] at e
      simp only [AddSubgroup.coe_add, AddSubgroup.coe_neg, Prod.fst_add, Prod.snd_add, Prod.fst_neg,
        Prod.snd_neg, map_add, map_neg, LinearMap.neg_apply, a2, AdjointGeneratingTriple.sym_add_right_1, AdjointGeneratingTriple.sym_neg_left,
        AdjointGeneratingTriple.sym_self_eq_zero, neg_zero, add_zero, Complex.ofReal_zero, mul_zero, AdjointGeneratingTriple.ex_zero_2, map_one,
        mul_one, one_mul, mul_eq_left₀ (c0 γ)] at e
      exact ⟨fun z => by rw [h1, e, one_mul], fun a => by rw [h2, e, one_mul]⟩
  refine ⟨H, ϑ, aeval_mem_span_of_quotient_span, fun l hl => ?_, fun z a k => ?_, fun n n0 => ?_⟩
  · obtain ⟨l, rfl⟩ := P.surjective l
    exact (pe' l hl).1
  · obtain ⟨a', rfl⟩ := P.surjective z
    exact ⟨_, (hc ⟨_, exi_136.1 k⟩).trans (smul_smul _ _ _)⟩
  · obtain ⟨U, hU⟩ := exists_linear_section_of_lattice def_101 (K := n * (4 * n)) (by positivity)
    have eight_mul_sq_le_add_three_cube : ((4 * n : ℕ) : ℝ) ≠ 0 := by positivity
    have exists_monic_division_degree_bound : ∀ a, n • a ∈ K → ∃ γ : Γ, ((n * (4 * n)) • γ).1.2 ∈ L ∧
        ((4 * n) • γ).1 = (a, U a) := fun a ha => by
      have e : ∀ x : V (Fin g), (4 * n) • ((4 * n : ℕ) : ℝ)⁻¹ • x = x := fun x => by
        rw [← Nat.cast_smul_eq_nsmul ℝ, smul_inv_smul₀ eight_mul_sq_le_add_three_cube]
      have e' : (n * (4 * n)) • ((4 * n : ℕ) : ℝ)⁻¹ • a ∈ K := by rwa [mul_smul, e]
      exact ⟨⟨_, hU _ (h.le.1 e')⟩, (exists_bounded_integer_kernel_generators _).1 e',
        Prod.ext (e a) ((map_nsmul U _ _).symm.trans (congrArg U (e a)))⟩
    have co := fun {γ δ : Γ} => exists_quartic_duplication_matrix c0 par (n := n) (a := γ) (b := δ)
      (ρ := fun γ δ => σ (ex (16 * sym γ.1.1 δ.1.1)) / ex (A γ.1.2 δ.1.2))
      (L := L.comap ((AddMonoidHom.snd _ _).comp Γ.subtype))
      (fun _ _ _ => by
        simp only [AddSubgroup.coe_add, Prod.fst_add, Prod.snd_add, AdjointGeneratingTriple.sym_add_left_2, map_add,
          LinearMap.add_apply, Complex.ofReal_add, mul_add, AdjointGeneratingTriple.determinant_product_equations_add, map_mul]
        ring)
      (fun γ δ => by
        rw [div_mul_div_comm, ← map_mul, ← AdjointGeneratingTriple.determinant_product_equations_add, ← AdjointGeneratingTriple.determinant_product_equations_add, AdjointGeneratingTriple.sym_skew γ.1.1, a1 γ.1.2]
        simp [AdjointGeneratingTriple.ex_zero_2])
      (fun γ => by simp [a2, AdjointGeneratingTriple.sym_self_eq_zero, AdjointGeneratingTriple.ex_zero_2])
      fun γ l hl => by
        have := cp γ l hl 1 fun a => by rw [one_mul, (pe' l.1.2 hl).2]
        rw [one_mul] at this
        rw [div_mul_eq_mul_div, ← this, mul_div_cancel_right₀ _ (AdjointGeneratingTriple.ex_pow_succ_ne_zero _)]
    refine ⟨P.toLinearEquiv.toLinearMap ∘ₗ U, c 0, fun a ha => ?_⟩
    obtain ⟨γ, g1, g2⟩ := exists_monic_division_degree_bound a ha
    refine ⟨exi_136.2 (g2 ▸ ((4 * n) • γ).2), ?_, fun b hb => ?_⟩
    · have e := hc ((4 * n) • γ)
      rw [(co g1 g1).1, g2] at e
      exact e.trans (smul_smul _ _ _)
    · obtain ⟨δ, d1, d2⟩ := exists_monic_division_degree_bound b hb
      have e := (co g1 d1).2
      simp only [g2, d2] at e
      exact (div_eq_one_iff_eq (AdjointGeneratingTriple.ex_pow_succ_ne_zero _)).1 e

end PlaneCurveParametrizationData.J
