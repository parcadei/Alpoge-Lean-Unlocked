import P.ScaledAdjointWitness_M78153
set_option autoImplicit false
noncomputable section
namespace finite_scale_index.PadicLieComparison.analytic_slice_decomposition
open Matrix Filter MvPowerSeries RankedValueSpace RankedValueSpace.BoundedLieFiltration

theorem weight_neg_one_constraint {n l : ℕ} {H : multivariate_polynomial_analytic_hypothesis.WeightedLieBasis n l} {μ} {A : Type} [CommRing A] (G : PairedRepresentationBounds H μ A) {h W : complex_coordinate_condition n A} (e : h = G.h) {Y : transform_compatible n A}
    (lo : wit_100 H μ ⊤ W) (f : RingBifiltration H μ (Y * ex H W)) {a} (w : H.wt a ⬝ᵥ μ = -1) :
    W a = -(∑ b, Y a b * h b + ∑ b, (Y a b - (1 : transform_compatible n A) a b) * W b) := by
  have z : ((Y * ex H W) *ᵥ G.h) a = 0 := Finset.sum_eq_zero (s := Finset.univ) (f := fun b => (Y * ex H W) a b * G.h b)
    fun b _ => by
      by_cases y : G.h b = 0
      · rw [y, mul_zero]
      · exact mul_eq_zero_of_left (f a b (by rw [w, show H.wt b = 0 from G.valuation_tuple_equiv_zero b y]; simp)) _
  rw [← mulVec_mulVec, G.exp_mul_vec_eq_add lo, mulVec_add, ← e, Pi.add_apply] at z
  show _ = -((Y *ᵥ h) a + ((Y - 1) *ᵥ W) a)
  rw [sub_mulVec, one_mulVec, Pi.sub_apply]
  linear_combination z

theorem augmented_inverse_family : polynomial_extension_condition := fun D C s K N g d J _ => by
  let ι := {z : ℝ × (g.R →+* ℂ) × (g.R →+* MvPowerSeries (Fin d) ℂ) × complex_coordinate_condition s.s.N (MvPowerSeries (Fin d) ℂ) // 2 ≤ z.1 ∧
    (∀ a, z.2.1 (g.o a) = (a : K)) ∧ FormalPointLift (d := d) s g z.2.1 z.2.2.1 z.2.2.2 ∧
    ∀ j (ν : _ →₀ ℕ), ν.degree ≤ J → tangent_size z.1 ((z.2.2.1 (g.f j)).coeff ν)}
  have hX : ∀ i : ι, 2 ≤ i.1.1 := fun i => i.2.1
  suffices h : ScaledAdjointWitness (AnalyticAutomorphyFactor (Fin d) (OrthogonalTripotentDecomposition hX) (J + 1)) fun i => i.1.2.2.2 by
    haveI := (Finsupp.finite_of_degree_le (σ := Fin d) J).to_subtype
    obtain ⟨c, hc⟩ := eventually_norm_sub_fderiv_le_second_variable hX (fun z : Fin s.s.N × {ν : Fin d →₀ ℕ | ν.degree ≤ J} => co z.2.1 fun i => i.1.2.2.2 z.1)
      fun z => h _ _ (Nat.lt_succ_of_le z.2.2)
    exact ⟨c, fun X x ψ W a b e f i ν l => hc (i, ⟨ν, l⟩) ⟨(X, x, ψ, W), a, b, e, f⟩⟩
  obtain ⟨h, h1, h2⟩ := g.eta
  let Ψ : g.R →+* ι → MvPowerSeries (Fin d) ℂ := RingHom.pi fun i => i.1.2.2.1
  have a1 : Set.range g.o ∪ Set.range g.f ⊆ (AnalyticAutomorphyFactor (Fin d) (OrthogonalTripotentDecomposition hX) (J + 1)).comap Ψ := by
    rintro _ (⟨a, rfl⟩ | ⟨j, rfl⟩)
    · rw [SetLike.mem_coe, Subring.mem_comap, show Ψ (g.o a) = fun _ => .C ((a : K) : ℂ) from
        funext fun i => (i.2.2.2.1.pt.2 a).trans (congrArg _ (i.2.2.1 a))]
      exact constant_mem_automorphy_factor (algebraic_const_mem hX (a.isIntegral_coe.map (algebraMap K ℂ).toIntAlgHom).isAlgebraic)
    · exact fun ν e => ⟨1, fun i => by rw [pow_one]; exact i.2.2.2.2 j ν (Nat.le_of_lt_succ e)⟩
  have a2 := evaluation_family_mem_filtration hX h2 (fun i => i.1.2.2.1) (J + 1) fun r => (Subring.closure_le (t := (AnalyticAutomorphyFactor (Fin d) (OrthogonalTripotentDecomposition hX) (J + 1)).comap Ψ)).2 (Set.insert_subset
    (inv_mem_analytic_automorphy_factor hX (a := Ψ h) (b := Ψ h⁻¹.1) (Subring.closure_le.2 a1 h1) (by rw [← map_mul, h.mul_inv, map_one])) a1) r.2
  choose Y AnalyticPolynomials_1 DedekindArithmetic_10 AnalyticDerivatives_5 using fun i : ι => i.2.2.2.1.has_deriv_at_deformation
  have pol_105 : ∀ a b, co 0 (fun i => Y i a b) = fun _ => (1 : transform_compatible _ ℂ) a b := fun a b => funext fun i => congrFun₂ (AnalyticPolynomials_1 i) a b
  have hY : ∀ k ≤ J + 1, entrywise_intertwining_condition (AnalyticAutomorphyFactor (Fin d) (OrthogonalTripotentDecomposition hX) k) Y := fun k => by
    induction k with
    | zero => exact fun _ _ _ _ e => absurd e (Nat.not_lt_zero _)
    | succ k ih =>
      refine fun e a b => mem_succ_of_partial_derivatives_mem (fun _ => inv_mem_tripotent_decomposition hX) (pol_105 a b ▸ matrix_function_condition_one a b) fun j => ?_
      rw [show (fun i => pderiv j (Y i a b)) = _ from funext fun i => congrFun₂ (AnalyticDerivatives_5 i (pderiv j)) a b]
      refine entrywise_intertwining_condition.mul (ScaledAdjointWitness.ad fun c => ?_) (ih (by omega)) a b
      simp only [Finset.sum_apply]
      exact sum_mem_of_pointwise_mem fun l => mul_mem (pderiv_mem_analytic_automorphy_factor j (automorphy_factor_antitone e (a2 _))) (automorphy_factor_antitone (by omega) (a2 _))
  let τ : ℚ →+* MvPowerSeries (Fin d) ℂ := MvPowerSeries.C.comp (algebraMap ℚ ℂ)
  have G := (paired_bounds_of_monomial_circuit s).map τ
  suffices h : ∀ k ≤ J + 1, ScaledAdjointWitness (AnalyticAutomorphyFactor (Fin d) (OrthogonalTripotentDecomposition hX) k) fun i => i.1.2.2.2 from h _ le_rfl
  intro k
  induction k with
  | zero => exact fun _ _ _ e => absurd e (Nat.not_lt_zero _)
  | succ k ih =>
    intro e a
    by_cases w : s.H.wt a ⬝ᵥ s.μ = -1
    swap
    · rw [show (fun i : ι => i.1.2.2.2 a) = 0 from funext fun i => by_contra fun z => w (i.2.2.2.1.low.1 a z).1]
      exact zero_mem _
    have := neg_mem (add_mem (sum_mem_of_pointwise_mem fun b => mul_mem (hY _ e a b) (constant_mem_automorphy_factor (algebraic_const_mem hX (rational_cast_is_algebraic ((paired_bounds_of_monomial_circuit s).h b)))))
      (sum_mem_of_pointwise_mem fun b => mul_mem_analytic_automorphy_factor (sub_mem (hY _ e a b) (matrix_function_condition_one a b)) (by
        rw [map_sub, pol_105, sub_eq_zero]
        exact funext fun i => by simp [co, one_apply, apply_ite]) (ih (by omega) b)))
    rw [show (fun i : ι => i.1.2.2.2 a) = _ from funext fun i => weight_neg_one_constraint G ((paired_bounds_of_monomial_circuit s).map_paired_representation τ G) i.2.2.2.1.low.1 (DedekindArithmetic_10 i) w]
    exact this

end finite_scale_index.PadicLieComparison.analytic_slice_decomposition
