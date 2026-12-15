import P.BoundedLatticePairsOfMem_M20449
import P.ExistsFractionOfAdjoinEq_M81650
set_option autoImplicit false

noncomputable section
namespace ProjectiveVarieties_1.centralizes_rational_vector
open MvPolynomial Filter Topology SmoothHypersurfaces_1 AnalyticPolynomials_2
namespace AnalyticPolynomials_1
variable {n N a e : ℕ} {J : Type} {G : J → GeneratedDegreeBound N} {γ : Fin N → (Fin a → Fin (n + 1) → Fin N) → GeneratedDegreeBound N} {p : E n → E N} {y : E n}
def NormalizedMultiplicativeWeight (e : ℕ) (γ : Fin N → (Fin a → Fin (n + 1) → Fin N) → GeneratedDegreeBound N) (p : E n → E N) (y : E n) (ω : ℂ) : Prop :=
  ∀ l S, ω * eval (p y) (γ l S) = p y l ^ e * ∏ t, exi_136 p (S t) y
theorem exists_extension_of_transcendence_basis (h : ExponentialIntegrabilityBounds n a 0 e (Ideal.span (Set.range G)) γ) (m : p y ∈ con_100 G)
    (t : ∀ w, bounded_relation_complexity_comp G (p y) w = 0 → ∃ (a : ℂ) (u : E n), w = a • p y + fderiv ℂ p y u) :
    (∃ ω ≠ 0, NormalizedMultiplicativeWeight e γ p y ω) ∧ ∃ l S, eval (p y) (γ l S) ≠ 0 := by
  have z : Ideal.span (Set.range G) ≤ RingHom.ker (eval (p y)) := Ideal.span_le.2 (Set.range_subset_iff.2 m.2)
  obtain ⟨w, c, li, sp, c0, v⟩ := h.2 ℂ (RingHom.id ℂ) (p y) m.1 fun f q => z q
  choose r u hw using fun i => t (w i) (_root_.funext fun j => sp.le (Submodule.subset_span ⟨i, rfl⟩) (G j) (Ideal.subset_span ⟨j, rfl⟩))
  obtain ⟨b, hb⟩ : ∃ b, ∀ S : Fin (n + 1) → Fin N, (Matrix.of fun i j => w i (S j)).det = b * exi_136 p S y :=
    ⟨_, fun S => (congrArg Matrix.det (Matrix.ext fun i j => congrFun ((hw i).trans (row (r i) (u i)).symm) (S j))).trans
      (mul (Matrix.of fun i => Fin.cons (r i) (u i)) S)⟩
  have v' : ∀ l S, eval (p y) (γ l S) = c * p y l ^ e * (b ^ a * ∏ t, exi_136 p (S t) y) := fun l S => (v l S).trans (by
    rw [Finset.prod_congr rfl fun t _ => hb (S t), Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin])
  obtain ⟨S, s0⟩ := AnalyticPolynomials_2.row_100 li
  obtain ⟨l, analytic_at_of_local_condition⟩ := Function.ne_iff.1 m.1
  rw [hb] at s0
  have evr_100 := pow_ne_zero a (left_ne_zero_of_mul s0)
  have exi_122 := mul_ne_zero c0 evr_100
  refine ⟨⟨_, inv_ne_zero exi_122, fun l S => ?_⟩, l, fun _ => S, (v' l _).trans_ne (mul_ne_zero (mul_ne_zero c0 (pow_ne_zero _ analytic_at_of_local_condition))
    (mul_ne_zero evr_100 (Finset.prod_ne_zero_iff.2 fun _ _ => right_ne_zero_of_mul s0)))⟩
  rw [v', inv_mul_eq_iff_eq_mul₀ exi_122]
  ring
theorem pull (h : ExponentialIntegrabilityBounds n a 0 e (Ideal.span (Set.range G)) γ) {p' : E n → E N} {τ : E n → E n} {s : E n → ℂ} {ω : ℂ}
    (b : AnalyticAt ℂ p y) (b' : AnalyticAt ℂ p' (τ y)) (t : AnalyticAt ℂ τ y) (d : AnalyticAt ℂ s y)
    (q : ∀ᶠ z in 𝓝 y, s z ≠ 0 ∧ p' (τ z) = s z • p z) (v : NormalizedMultiplicativeWeight e γ p' (τ y) ω) :
    NormalizedMultiplicativeWeight e γ p y ((exists_section_derivative_matrix (fderiv ℝ τ y)).det ^ a * ω) := fun l S => by
  have k₀ : ∀ i, (exists_section_derivative_matrix (fderiv ℝ τ y)).det * exi_136 p' (S i) (τ y) = s y ^ (n + 1) * exi_136 p (S i) y := fun i =>
    homogeneous_relations_change_basis b.differentiableAt b'.differentiableAt t.differentiableAt d.differentiableAt (q.mono fun _ => And.right) (S i)
  have k := Finset.prod_congr (s₁ := Finset.univ) rfl fun i _ => k₀ i
  rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_const, Finset.prod_const, Finset.card_univ, Fintype.card_fin] at k
  have u := v l S
  rw [q.self_of_nhds.2, eval_weighted_homogeneous_scale (h.1 _ _), Pi.smul_apply, smul_eq_mul, add_zero] at u
  refine mul_left_cancel₀ (pow_ne_zero (e + a * (n + 1)) q.self_of_nhds.1) ?_
  linear_combination (exists_section_derivative_matrix (fderiv ℝ τ y)).det ^ a * u + (s y * p y l) ^ e * k
end AnalyticPolynomials_1
open AnalyticPolynomials_1
theorem ideal_condition_of_analytic_lattice : AnalyticLatticeHypotheses → coordinate_model_condition := by
  intro o n N d a e J G Z ε γ a0 pj h
  have pt := o.exists_minor_with_bounded_coordinates_1
  choose P hP using fun x : Z.M => (pj.integral_of_derivation_valuation_bounds _).1 (Z.integral_of_derivation_valuation_bounds x) x (mem_chart_source _ x)
  have k := fun (c : AnalyticLocalSection n Z.M) p x (q : HomogeneousEliminationData G ε c p x) => exists_extension_of_transcendence_basis h q.2.self_of_nhds.2.1 fun w => (q.2.self_of_nhds.2.2.2 w).1
  choose Ω h_le_1061 h_mem_2487 using fun x => (k _ _ x (hP x)).1
  have key : ∀ (c : AnalyticLocalSection n Z.M) p y, y ∈ c.target → HomogeneousEliminationData G ε c p (c.symm y) → NormalizedMultiplicativeWeight e γ p y (local_section_value_2 a Ω c y) := fun c p y m r => by
    obtain ⟨-, t, s, derivative_transformed_section, w⟩ := (pt n N d J Z.M G ε c _ p (P (c.symm y)) _).2 ((pt n N d J Z.M G ε c c p p _).1 r).1
      ((pt n N d J Z.M G ε _ c _ p _).1 (hP (c.symm y))).1
    have b := r.2.self_of_nhds.1.1
    rw [c.right_inv m] at t derivative_transformed_section w b
    exact AnalyticPolynomials_1.pull h (τ := chartAt (E n) (c.symm y) ∘ c.symm) b (hP (c.symm y)).2.self_of_nhds.1.1 t derivative_transformed_section w (h_mem_2487 (c.symm y))
  refine ⟨Ω, ⟨a0, fun x => ⟨h_le_1061 x, _, Z.integral_of_derivation_valuation_bounds x, mem_chart_source _ x, ?_⟩⟩, fun c p x _ q =>
    ⟨(k c p x q).2, key c p (c x) (c.map_source q.1) (by rwa [c.left_inv q.1])⟩⟩
  obtain ⟨l, S, n0⟩ := (k _ _ x (hP x)).2
  have q := hP x
  generalize chartAt (E n) x = c at q n0 ⊢
  generalize P x = p at q n0
  have b := q.2.self_of_nhds.1.1
  have g : AnalyticAt ℂ (fun y => eval (p y) (γ l S)) (c x) := (AnalyticOnNhd.eval_mvPolynomial _ _ trivial).comp_of_eq' b rfl
  have f : AnalyticAt ℂ (fun y => p y l ^ e * (∏ t, exi_136 p (S t) y) / eval (p y) (γ l S)) (c x) :=
    (((analyticAt_pi_iff.1 b l).fun_pow e).fun_mul (Finset.analyticAt_fun_prod _ fun t _ => ana_103 b (S t))).fun_div g n0
  refine (f.congr ?_).eventually_analyticAt.mono fun _ => AnalyticAt.differentiableAt
  filter_upwards [((pt n N d J Z.M G ε c c p p x).1 q).2, g.continuousAt.eventually_ne n0,
    c.open_target.mem_nhds (c.map_source q.1)] with y r n1 m
  rw [div_eq_iff n1]
  exact (key c p y m r l S).symm
end ProjectiveVarieties_1.centralizes_rational_vector
