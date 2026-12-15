import P.NumberFieldRelationCondition_M35649
import P.PrimeDvdOfDerivEqZeroOfResidueEqZero_M93646
import P.LocalCongruenceOfIntertwining_M77392
import P.ExistsUniformValuationBoundOfIsAlgebra_M02019
import P.ValuationBoundOfDerivationStability_M19108
import P.AevalPreservesCongruence_M19918

set_option autoImplicit false
set_option synthInstance.maxSize 9999
set_option synthInstance.maxHeartbeats 400000
noncomputable section
namespace PolynomialMethods.IntegralExtensionTheory.PolynomialMatrix
open MvPolynomial Filter Topology Metric K finite_scale_index.Z
open SiegelGeometry.F (Alg_100)
variable {σ : Type} [Fintype σ] {R : ℕ} {S : (σ → ℂ) → Prop} {b : σ → ℂ}

theorem finite_zero_free_polydisc (R : ℕ) : {P : MvPolynomial σ ℂ | ZeroFreePolydisc R P}.Finite := by
  classical
  exact ((Set.Finite.pi' fun _ : MonomialPhaseOperator σ R => ValuedPolynomial_2.finite_dependent_elements R).image valuation_bound_polynomial_eval).subset fun P h => ⟨fun m => P.coeff (local_congruence_of_intertwining m), fun m => h.2 _, reconstruct_from_coefficients h.1⟩
theorem rational_matrix_bound_of_similitude {z : ℂ} (h : is_dependent_over_set R z) : z ∈ Alg_100 := let ⟨P, a, _, _, e⟩ := h
  mem_algebraicClosure_iff.2 (IsAlgebraic.extendScalars (algebraMap ℤ ℚ).injective_int ⟨P, a, e⟩)
omit [Fintype σ] in
theorem integer_constraint_entry (b : σ → ℂ) : b ∈ upper_half_plane_quadruple b := (zeroLocus_span _).ge fun _ p => p.2
theorem mab_100 (h : bounded_automorphy_condition R S) (s : S b) : ∀ᶠ y in 𝓝 b, y ∈ upper_half_plane_quadruple b → S y := by
  obtain ⟨f, e⟩ : ∃ f : WeightedAutomorphyFactor.ι ℂ (σ → ℂ) → σ, ∀ y : σ → ℂ, WeightedAutomorphyFactor.e (K := ℂ) y = y ∘ f := ⟨Prod.fst, fun _ => funext fun _ => rfl⟩
  replace e : ∀ (y : σ → ℂ) P, ev (K := ℂ) y P = eval y (rename f P) := fun y P => by rw [ev, e, eval_rename]
  have : ∀ᶠ y in 𝓝 b, ∀ P ∈ {P | ZeroFreePolydisc R P}, ∀ Q ∈ {P | ZeroFreePolydisc R P},
      eval b (rename f P) ≠ eval b (rename f Q) → eval y (rename f P) ≠ eval y (rename f Q) :=
    (eventually_all_finite (finite_zero_free_polydisc R)).2 fun P _ => (eventually_all_finite (finite_zero_free_polydisc R)).2 fun Q _ => eventually_imp_distrib_left.2
      fun n => (isOpen_ne_fun (MvPolynomial.continuous_eval _) (MvPolynomial.continuous_eval _)).mem_nhds n
  filter_upwards [this] with y k m
  refine h () b () y (fun P Q p q => ?_) s
  change ev b P = ev b Q ↔ ev y P = ev y Q
  rw [e, e, e, e]
  refine ⟨fun u => sub_eq_zero.1 ((map_sub _ _ _).symm.trans (m _ (Ideal.subset_span ⟨fun i => ?_, (map_sub _ _ _).trans (sub_eq_zero.2 u)⟩))),
    fun u => by_contra fun n => k P p Q q n u⟩
  rw [coeff_sub]
  exact sub_mem (exists_polynomial_lift_with_support _ (fun j => rational_matrix_bound_of_similitude (p.2 j)) i) (exists_polynomial_lift_with_support _ (fun j => rational_matrix_bound_of_similitude (q.2 j)) i)

theorem exists_siegel_transform : number_field_relation_condition_1 := fun σ _ R S P Q _ h n => by_contra fun c => n (by
  have : Countable Alg_100 := ((Algebraic.countable ℚ ℂ).mono fun _ => mem_algebraicClosure_iff.1 : (Alg_100 : Set ℂ).Countable)
  have d : ∀ (T : MvPolynomial σ ℂ) y, DifferentiableAt ℂ (eval · T) y := fun T y =>
    (AnalyticOnNhd.eval_mvPolynomial T y trivial).differentiableAt
  refine (lie_102 (B := {b | S b ∧ eval b Q ≠ 0}) (g := fun b => eval b P / eval b Q) (τ := upper_half_plane_quadruple) (prime_dvd_of_deriv_eq_zero_of_residue_eq_zero Alg_100) fun b m => ?_).mono
    (by rintro z ⟨b, u, v, e⟩; exact ⟨b, ⟨u, v⟩, (eq_div_of_mul_eq v e).symm⟩)
  obtain ⟨s, I, bs⟩ := PadicComplexValuation.exists_galois_rigid_equations b
  obtain ⟨f, pair_eq_code_of_equality, H⟩ := A.valuation_bound_of_derivation_stability s σ b I bs
  obtain ⟨β, ⟨ana_103, e1⟩, e2, -⟩ := H b (integer_constraint_entry b) pair_eq_code_of_equality
  have e := e2.self_of_nhds (integer_constraint_entry b)
  have t : Tendsto β (𝓝 (b ∘ I)) (𝓝 b) := by have := ana_103.continuousAt.tendsto; rwa [← e] at this
  have k := algebraic_relation_of_cofinite_specializations (β := β) (w₀ := b ∘ I) (g := fun b => eval b P / eval b Q) (T := fun b => S b ∧ eval b Q ≠ 0) (by
      filter_upwards [ana_103.eventually_analyticAt, e1, t.eventually (mab_100 h m.1), t.eventually ((d Q b).continuousAt.eventually_ne m.2)]
        with w a1 a2 a3 le_one_sub_inv_mul using ⟨a1.differentiableAt, a3 a2.1, le_one_sub_inv_mul⟩)
    (fun y u => by simp only [div_eq_mul_inv]; exact (d P y).mul ((d Q y).inv u.2))
    fun x u v => by_contra fun z => c ⟨x, u, fun t a => (v t a).1, (v 0 (mem_ball_self one_pos)).2, z⟩
  filter_upwards [e2, (show Continuous fun y : σ → ℂ => y ∘ I by fun_prop).continuousAt.eventually k] with y a1 a2 u
  rwa [← a1 (u ▸ integer_constraint_entry y), ← e] at a2)

theorem torsion_vanishing_of_degree_bound : analytic_differential_criterion := fun σ _ R S P b n h d z x s => by
  classical
  have : ScaleDominates (det_102 b) (Fintype.card σ) 0 := ⟨n⟩
  have := (HasBoundedRelationComplexity.reindex_bounded_family (s := det_102 b) h).comp
  obtain ⟨xs, hx⟩ := frobenius_semilinear_generation (μ := MonomialPhaseOperator σ R) (fun x m => ∏ i, x i ^ (m i).1) s
  have c := bound_of_contains_special_linear b (smooth_transition_chain_rule ℂ (MonomialPhaseOperator σ R → σ → ℂ))
  obtain ⟨⟨distinguished_filtration, ⟨a, e⟩, q⟩, -⟩ := box_parametrization_principle.polynomial_methods_valuation_extension_principle Unit (MonomialPhaseOperator σ R → σ → ℂ) _ (NumberFieldPolynomials_5.exi_138 b) (bound_of_contains_special_linear b _) c (fun _ p => (∀ m, S (p.2 m)) ∧
    ∀ c : MonomialPhaseOperator σ R → ℂ, (∀ m, eval (p.2 m) (valuation_bound_polynomial_eval c) = 0) → ∀ x, S x → eval x (valuation_bound_polynomial_eval c) = 0) (bounded_relation_estimate b) () () xs (by simpa only [eval_bounded_polynomial_1] using hx)
  have al := box_parametrization_principle.weighted_vanishing_transfer.1 Unit _ _ (NumberFieldPolynomials_5.exi_138 (NumberFieldPolynomials_5.exi_138 b)) (NumberFieldPolynomials_5.polynomial_sum_range_bound (bound_of_contains_special_linear b _)) (NumberFieldPolynomials_5.polynomial_sum_range_bound c) () distinguished_filtration (·.elim) q
  rw [NumberFieldPolynomials_5.iterate_bound_add, NumberFieldPolynomials_5.iterate_bound_add] at al
  have := e (fun m => P.coeff (local_congruence_of_intertwining m))
  rw [reconstruct_from_coefficients d] at this
  exact this (fun m => z _ (a m) fun j => AckermannBounds_1.is_dependent_over_set_mono_1 (al (m, j)) (NumberFieldPolynomials_5.up le_rfl)) x s

end PolynomialMethods.IntegralExtensionTheory.PolynomialMatrix
