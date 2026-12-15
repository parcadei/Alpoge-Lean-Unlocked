import P.ExistsAuxiliaryOfOrbitApproximation_M38261
import P.EvalAuxiliaryGraphPolynomial_M44050
import P.MemPeriodLatticeIff_M92043
import P.DifferentiableThetaValue_M12865
import P.ExistsSiegelCombinationMatrix_M51659

namespace NumberFieldEmbeddings_1

open ComplexArithmetic.K Matrix w_arith.AbelianHeights_1 MvPolynomial ArithmeticAnalysis Filter Topology

variable {g M r : ℕ} {ι : Type} [Fintype ι] {f : (Fin g → ℂ) → ι → ℂ} {Λ : AddSubgroup (Fin g → ℂ)}
  {Ω : Matrix (Fin g) (Fin g) ℂ}

theorem Pro_100.projective_torus_dependence (h : Pro_100 f Λ) (dep : ∀ L : (ι → ℂ) →ₗ[ℂ] (Option (Option (Fin g)) → ℂ),
      ∃ Q : MvPolynomial _ ℂ, Q ≠ 0 ∧ Q.IsHomogeneous r ∧ ∀ z, eval (L (f z)) Q = 0) {p : ι → ℂ}
    (hp : ∀ G : MvPolynomial ι ℂ, G.IsHomogeneous r → (∀ z, eval (f z) G = 0) → eval p G = 0) :
    ∃ z, ∃ a : ℂ, p = a • f z := by
  rcases eq_or_ne p 0 with rfl | p₀
  · exact ⟨0, 0, (zero_smul _ _).symm⟩
  obtain ⟨i, hi⟩ := Function.ne_iff.1 (h.ne_zero 0)
  let φ (x : ℂ × (Fin g → ℂ)) : ι → ℂ := x.1 • f x.2
  have ana_103 (x) : AnalyticAt ℂ φ x := analyticAt_fst.smul
    ((analytic_on_nhd_of_differentiable_on_1 isOpen_univ h.differentiable.differentiableOn x.2 trivial).comp analyticAt_snd)
  have mab_100 {x : ℂ × (Fin g → ℂ)} (hx : x.1 ≠ 0) : ∀ᶠ y in 𝓝 x, φ y ∈ φ '' {x | x.1 ≠ 0} :=
    (continuous_fst.continuousAt.eventually_ne hx).mono fun y hy => ⟨y, hy, rfl⟩
  have closed : closure (φ '' {x | x.1 ≠ 0}) ⊆ {x | ∃ z, ∃ a : ℂ, x = a • f z} :=
    closure_minimal (by rintro _ ⟨x, -, rfl⟩; exact ⟨x.2, x.1, rfl⟩) h.is_closed_torus_cone
  obtain ⟨w, hw⟩ := complex_cone_projection (τ := Option (Fin g)) (E := ℂ × (Fin g → ℂ)) (by simp [add_comm]) (r := r)
    (T := φ '' {x | x.1 ≠ 0}) (χ := fun _ : Unit => i)
    (by rintro _ ⟨x, hx, rfl⟩ c hc; exact ⟨(c * x.1, x.2), mul_ne_zero hc hx, mul_smul _ _ _⟩)
    (by
      rintro _ ⟨⟨c, z⟩, hc, rfl⟩
      refine ⟨φ, (c, z), ana_103 _, rfl, mab_100 hc, ?_⟩
      rintro ⟨a, t⟩ wed_100
      rw [show fderiv ℂ φ (c, z) = _ from ((hasFDerivAt_fst (𝕜 := ℂ) (p := (c, z))).smul
        ((h.differentiable z).hasFDerivAt.comp (c, z) hasFDerivAt_snd)).fderiv] at wed_100
      have e : c • fderiv ℂ f z t + a • f z = 0 := by simpa using wed_100
      have ht : t = 0 := h.projective_derivative_injective z t (c⁻¹ * -a) (by
        rw [mul_smul, neg_smul, ← eq_neg_of_add_eq_zero_left e, inv_smul_smul₀ hc])
      have ha : a = 0 := by simpa [ht, h.ne_zero z] using e
      rw [ha, ht, Prod.mk_zero_zero])
    (fun _ => ⟨_, ⟨(1, 0), one_ne_zero, rfl⟩, by simpa [φ] using hi⟩)
    (fun q hq k => by
      obtain ⟨z, a, rfl⟩ := closed hq
      exact ⟨(a, z), left_ne_zero_of_mul (k ()), rfl⟩)
    (by
      rintro G _ ⟨x, hx, rfl⟩ hG _ ⟨y, -, rfl⟩
      exact AnalyticOnNhd.eqOn_zero_of_preconnected_of_eventuallyEq_zero (f := fun x => eval (φ x) G)
        (fun x _ => (AnalyticOnNhd.eval_mvPolynomial G _ trivial).comp (ana_103 x)) isPreconnected_univ (z₀ := x) trivial
        ((tendsto_nhdsWithin_iff.2 ⟨(ana_103 x).continuousAt, mab_100 hx⟩).eventually hG) trivial)
    fun L => (dep L).imp fun Q k => ⟨k.1, k.2.1, by
      rintro _ ⟨x, -, rfl⟩
      rw [map_smul, NumberFieldEmbeddings_1.eval_smul_of_homogeneous_ternary k.2.1, k.2.2, mul_zero]⟩
  exact closed (homogeneous_projection_relation hw p₀ fun G hG k =>
    hp G hG fun z => k _ ⟨(1, z), one_ne_zero, one_smul _ _⟩)

private theorem Pro_100.comp (h : Pro_100 f Λ) (L : (ι → ℂ) ≃L[ℂ] (ι → ℂ)) : Pro_100 (L ∘ f) Λ := by
  refine ⟨L.differentiable.comp h.differentiable, fun z => L.map_ne_zero_iff.2 (h.ne_zero z),
    fun z t c k => h.projective_derivative_injective z t c (L.injective ?_), fun z w => ?_, h.compact⟩
  · rw [L.comp_fderiv] at k
    exact k.trans (map_smul L c _).symm
  · rw [← h.fibre]
    exact exists_congr fun c => by rw [Function.comp, Function.comp, ← map_smul, L.injective.eq_iff]

private theorem exists_vanishing_homogeneous_polynomial (h : Adj_101 Ω) (hM : M ≠ 0) (h₂ : Even M)
    (L : (FiniteRelationWitnesses (Fin g) M → ℂ) →ₗ[ℂ] (Option (Option (Fin g)) → ℂ)) : ∃ Q : MvPolynomial _ ℂ, Q ≠ 0 ∧
      Q.IsHomogeneous (polynomial_level_bound g M) ∧ ∀ a, eval (L (exi_109 M Ω a)) Q = 0 := by
  obtain ⟨R, hR, hi⟩ := plane_point_data.exists_independent_homogeneous_family (κ := Option (Fin g)) (((g + 1) * M ^ 2) ^ g)
  rw [Fintype.card_option, Fintype.card_fin] at hR
  refine plane_point_data.exists_vanishing_of_eval_dependent (fun a => L (exi_109 M Ω a)) hR hi fun hi => ?_
  have e := Wei_100.elliptic_relation_descent h h₂ hM (by positivity) (fun u => Wei_100.eval (x := fun a => L (exi_109 M Ω a)) (w := 1)
    (fun v => by
      have e : (fun a => L (exi_109 M Ω a) v) =
          ∑ b, (fun _ => L (fun j => if b = j then 1 else 0) v) * fun a => exi_109 M Ω a b := by
        funext x
        rw [LinearMap.pi_apply_eq_sum_univ]
        simp [mul_comm]
      rw [e]
      exact Finset.sum_induction _ _ (fun _ _ => Wei_100.add) Wei_100.exists_bounded_local_ideal_expansion fun b _ =>
        (Wei_100.const _).mul (weighted_frame_generic_point h h₂ b)) (hR u)) hi
  rw [Fintype.card_fun, Fintype.card_option, Fintype.card_fin, Fintype.card_fin, mul_right_comm,
    mul_pow _ (_ ^ g), ← pow_succ'] at e
  exact e.not_gt (Nat.pow_lt_pow_left (Nat.lt_succ_self _) g.succ_ne_zero)

theorem exists_smul_theta_value (h : Siegel_1 Ω) (hM : M ≠ 0) (h₂ : Even M) {p : Der_100 g M → ℂ}
    (hp : ∀ G : MvPolynomial _ ℂ, G.IsHomogeneous (polynomial_level_bound g M) → (∀ z, eval (the_102 M Ω z) G = 0) →
      eval p G = 0) : ∃ z, ∃ a : ℂ, p = a • the_102 M Ω z := by
  obtain ⟨P, hP⟩ := Adj_101.exists_continuous_linear_equiv_uniformization h
  let L : (FiniteRelationWitnesses (Fin g) M → ℂ) ≃L[ℂ] (FiniteRelationWitnesses (Fin g) M → ℂ) := .piCongrRight fun b =>
    .unitsEquivAut ℂ (Units.mk0 (complex_relation_coefficient b) (ex_ne_zero_2 _))
  have link (w) : ∃ (a : V (Fin g)) (c d : ℂ), c ≠ 0 ∧ d ≠ 0 ∧ eve_101 Ω a = (M : ℂ) • w ∧ exi_109 M Ω a = c • weierstrass_root_parameters M Ω w ∧
      the_102 M Ω ((M : ℂ) • w) = d • L (weierstrass_root_parameters M Ω w) := by
    obtain ⟨a, rfl⟩ := hP ▸ P.surjective w
    have e₁ : eve_101 Ω ((M : ℝ) • a) = (M : ℂ) • eve_101 Ω a := by rw [scale_estimate_real_smul, Complex.ofReal_natCast]
    have e₂ : exi_109 M Ω ((M : ℝ) • a) = _ := Eq.trans (funext fun b => generic_point_eq_orbit_eval h _ b) (Adj_101.four_tuple_congr h M a)
    obtain ⟨d, d₀, hd⟩ := normalized_point_identity (M := M) h ((M : ℝ) • a)
    refine ⟨_, _, _, ex_ne_zero_2 _, mul_ne_zero d₀ (ex_ne_zero_2 (M ^ 2 * (complex_of_rooted_direction_system a.1 ⬝ᵥ eve_101 Ω a))), e₁, e₂,
      funext fun b => ?_⟩
    rw [← e₁, hd, e₂]
    change _ = _ * (weierstrass_root_parameters M Ω (eve_101 Ω a) b * complex_relation_coefficient b)
    simp only [Pi.smul_apply, smul_eq_mul]
    ring
  obtain ⟨w, a, rfl⟩ := ((exists_projective_torus_embedding h h₂ hM).comp L).projective_torus_dependence (r := polynomial_level_bound g M) (p := p)
    (fun A => (exists_vanishing_homogeneous_polynomial h hM h₂ (A ∘ₗ L.toLinearEquiv.toLinearMap)).imp fun Q k => ⟨k.1, k.2.1, fun w => by
      obtain ⟨a, c, -, c₀, -, -, e, -⟩ := link w
      have := k.2.2 a
      rw [e, map_smul, NumberFieldEmbeddings_1.eval_smul_of_homogeneous_ternary k.2.1] at this
      exact (mul_eq_zero.1 this).resolve_left (pow_ne_zero _ c₀)⟩)
    fun G hG k => hp G hG fun z => by
      obtain ⟨-, -, d, -, -, -, -, e⟩ := link ((M : ℂ)⁻¹ • z)
      rw [smul_inv_smul₀ (Nat.cast_ne_zero.2 hM)] at e
      rw [e, NumberFieldEmbeddings_1.eval_smul_of_homogeneous_ternary hG]
      exact mul_eq_zero_of_right _ (k _)
  obtain ⟨-, -, d, -, d₀, -, -, e⟩ := link w
  exact ⟨_, a * d⁻¹, by rw [e, mul_smul, inv_smul_smul₀ d₀]; rfl⟩

end NumberFieldEmbeddings_1
