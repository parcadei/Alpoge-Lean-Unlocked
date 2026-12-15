import Mathlib.Analysis.InnerProductSpace.OfNorm
import P.MemPeriodLatticeIffExistsVector_M32791
import P.SecondDerivativeEqFderiv_M95827
import P.ExistsLocalQuotient_M15966
import P.SectionValueEqRestriction_M28098

section

open ExplicitBounds_1.AbelianVariety_1 ExplicitBounds_1.torsion_conjecture ExplicitBounds_1.ArithmeticLinearAlgebra
namespace ExplicitBounds_1.SchemeDifferential_1

open CategoryTheory AlgebraicGeometry Matrix Filter Topology
variable {g : ℕ} {I : Type} [Fintype I] {Λ : AddSubgroup (Fin g → ℂ)}
  {R : Set (Fin g → ℂ) → ((Fin g → ℂ) → I → ℂ) → Prop} {Ω H N : Matrix (Fin g) (Fin g) ℂ}
  {s : Matrix (Fin g) (Fin g) ℤ} {M : padic_galois_group} {e : rational_alg_closure →+* ℂ} {B : ProperIntegralVariety M}
    {w : B.X ⟶ B.X}
  {j : period_coordinate_space (Fin g) →+ variety_base_change B (e.comp (algebraMap M rational_alg_closure))} {σ : RingAut ℂ}
section
open Metric
section
variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {L : (E → F) → E → Prop}
  (congr : ∀ f f' x, L f x → f =ᶠ[𝓝 x] f' → L f' x)
  (lie_representation_subquotient : ∀ f f' x, L f x → L f' x → ∃ f'', (∀ y, L f' y → L f'' y) ∧ f'' =ᶠ[𝓝 x] f)
  (ident : ∀ (U : Set E) f f' x, IsPreconnected U → (∀ y ∈ U, L f y ∧ L f' y) → x ∈ U →
    f =ᶠ[𝓝 x] f' → ∀ y ∈ U, f =ᶠ[𝓝 y] f')
include congr lie_representation_subquotient ident

theorem glue_local_representatives {V G : Set E} {U : E → Set E} (hV : Convex ℝ V) (hU : ∀ y,
    Convex ℝ (U y))
    {f : E → F} (hf : ∀ x ∈ V, L f x) (h₁ : ∀ y ∈ G, y ∈ U y ∧ ∃ f, ∀ x ∈ U y, L f x)
    (h₂ : ∀ y ∈ G, ∀ᶠ y' in 𝓝 y, y' ∈ G ∧ y' ∈ U y ∧ (U y ∩ U y' ∩ V).Nonempty) :
    ∃ f, ∀ x ∈ G, L f x := by
  have k : ∀ y, ∃ f', y ∈ G → (∀ x ∈ U y, L f' x) ∧ ∀ x ∈ U y ∩ V, f' =ᶠ[𝓝 x] f := fun y => by
    by_cases hy : y ∈ G
    swap
    · exact ⟨f, fun a => (hy a).elim⟩
    obtain ⟨f₁, a⟩ := (h₁ y hy).2
    obtain ⟨w, ⟨b, -⟩, c⟩ := (h₂ y hy).self_of_nhds.2.2
    obtain ⟨f₂, d, e⟩ := lie_representation_subquotient f f₁ w (hf w c) (a w b)
    exact ⟨f₂, fun _ => ⟨fun x hx => d x (a x hx), ident _ _ _ w ((hU y).inter hV).isPreconnected
      (fun x hx => ⟨d x (a x hx.1), hf x hx.2⟩) ⟨b, c⟩ e⟩⟩
  choose u hu using k
  refine ⟨fun y => u y y, fun y hy => congr (u y) _ y ((hu y hy).1 y (h₁ y hy).1) ?_⟩
  filter_upwards [h₂ y hy] with y' ⟨a, b, w, ⟨c, d⟩, e⟩
  exact (ident _ _ _ w ((hU y).inter (hU y')).isPreconnected
    (fun x hx => ⟨(hu y hy).1 x hx.1, (hu y' a).1 x hx.2⟩) ⟨c, d⟩
    (((hu y hy).2 w ⟨c, e⟩).trans ((hu y' a).2 w ⟨d, e⟩).symm) y' ⟨b, (h₁ y' a).1⟩).self_of_nhds

theorem exists_global_of_local [ProperSpace E] (ex : ∀ x, ∃ f, ∀ᶠ y in 𝓝 x, L f y) :
    ∃ f, ∀ x, L f x := by
  have k : ∀ ρ : ℝ, 0 ≤ ρ → ∃ f, ∀ x ∈ ball (0 : E) ρ, L f x := fun ρ hρ => by
    choose f hf using ex
    obtain ⟨δ, δ0, hδ⟩ := lebesgue_number_lemma_of_metric (isCompact_closedBall (0 : E) (ρ + 1))
      (c := fun x => interior {y | L (f x) y}) (fun _ => isOpen_interior)
      fun x _ => Set.mem_iUnion.2 ⟨x, mem_interior_iff_mem_nhds.2 (hf x)⟩
    obtain ⟨ε, ε0, h_loc_22067, h_loc_16105⟩ : ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 ∧ ε + ε ≤ δ :=
      ⟨min 1 (δ / 2), by positivity, min_le_left _ _, by linarith [min_le_right 1 (δ / 2)]⟩
    have a : ∀ y : E, ‖y‖ ≤ ρ + 1 → ∃ f, ∀ x ∈ ball y (ε + ε), L f x := fun y hy =>
      (hδ y (mem_closedBall_zero_iff.2 hy)).elim fun i hi =>
        ⟨f i, fun x hx => interior_subset (hi (ball_subset_ball h_loc_16105 hx))⟩
    have b : ∀ n : ℕ, (n + 1) * ε ≤ ρ + 1 → ∃ f, ∀ x ∈ ball (0 : E) ((n + 1) * ε), L f x := by
      intro n hn
      induction n with
      | zero =>
        obtain ⟨f, hf⟩ := a 0 (by simp; linarith)
        exact ⟨f, fun x hx => hf x (ball_subset_ball (by simp [ε0.le]) hx)⟩
      | succ n ih =>
        push_cast at hn ⊢
        obtain ⟨f, hf⟩ := ih (by linarith)
        refine glue_local_representatives congr lie_representation_subquotient ident (convex_ball _ _) (fun y =>
          convex_ball y (ε + ε)) hf
          (fun y hy => ⟨mem_ball_self (by positivity), a y ((mem_ball_zero_iff.1 hy).le.trans hn)⟩)
          fun y hy => ?_
        obtain ⟨w, c, d⟩ := exists_dist_lt_lt (x := y) (z := 0) ε0
          (by positivity : 0 < (n + 1 : ℝ) * ε) (by rwa [← add_one_mul])
        filter_upwards [isOpen_ball.mem_nhds hy, ball_mem_nhds y ε0] with y' e e'
        refine ⟨e, ball_subset_ball (by linarith) e', w, ⟨mem_ball'.2 (by linarith), ?_⟩, d⟩
        exact mem_ball'.2 ((dist_triangle _ y _).trans_lt (add_lt_add e' c))
    have c := Nat.floor_le (div_nonneg hρ ε0.le)
    have d := Nat.lt_floor_add_one (ρ / ε)
    rw [le_div_iff₀ ε0] at c
    rw [div_lt_iff₀ ε0] at d
    obtain ⟨f, hf⟩ := b ⌊ρ / ε⌋₊ (by linarith)
    exact ⟨f, fun x hx => hf x (ball_subset_ball d.le hx)⟩
  obtain ⟨f, hf⟩ := k 1 zero_le_one
  obtain ⟨f', h'⟩ := glue_local_representatives congr lie_representation_subquotient ident (G := Set.univ) (convex_ball _ _)
    (fun y => convex_ball 0 (‖y‖ + 1)) hf (fun y _ => ⟨by simp, k _ (by positivity)⟩) fun y _ => by
      filter_upwards [isOpen_ball.mem_nhds (show y ∈ ball 0 (‖y‖ + 1) by simp)] with y' e
      exact ⟨trivial, e, 0, ⟨mem_ball_self (by positivity), mem_ball_self (by positivity)⟩,
        mem_ball_self one_pos⟩
  exact ⟨f', fun x => h' x trivial⟩

end

variable {φ : Set (Fin g → ℂ) → ((Fin g → ℂ) → I → ℂ) → (Fin g → ℂ) → ℝ} {f f' : (Fin g → ℂ) → I →
    ℂ}
  {x : Fin g → ℂ}

variable (R φ H) in
def analytic_at_point_1 (f : (Fin g → ℂ) → I → ℂ) (x : Fin g → ℂ) : Prop :=
  ∃ W q, ∃ c : (Fin g → ℂ) → ℂ, R W q ∧ ∀ᶠ z in 𝓝 x, z ∈ W ∧ DifferentiableAt ℂ c z ∧ c z ≠ 0 ∧
    f z = c z • q z ∧
      ‖f z‖ * Real.exp (φ W q z) = Real.exp (Real.pi / 2 * (period_pairing_1 H z z).re) * ‖q z‖

theorem analytic_at_point_1.eventually_chart_single_eq_zero (a : analytic_at_point_1 R H φ f x) :
    ∀ᶠ y in 𝓝 x, analytic_at_point_1 R H φ f y := by
  obtain ⟨W, q, c, a, b⟩ := a
  exact b.eventually_nhds.mono fun y d => ⟨W, q, c, a, d⟩

theorem analytic_at_point_1.frequently_ne_zero_of_local_rep (h : LocalHolomorphicRepresentatives Λ R) (a : analytic_at_point_1 R H φ f x) :
    ∃ᶠ y in 𝓝 x, f y ≠ 0 := by
  obtain ⟨W, q, c, a, b⟩ := a
  exact (((h.integral_of_derivation_valuation_bounds W q a).2.2 x b.self_of_nhds.1).and_eventually b).mono fun y d =>
    d.2.2.2.2.1 ▸ smul_ne_zero d.2.2.2.1 d.1

theorem analytic_at_point_1.smul (a : analytic_at_point_1 R H φ f x) {u : ℂ} (hu : ‖u‖ = 1) :
    analytic_at_point_1 R H φ (u • f) x := by
  obtain ⟨W, q, c, a, b⟩ := a
  exact ⟨W, q, fun z => u * c z, a, b.mono fun z d => ⟨d.1, d.2.1.const_mul u,
    mul_ne_zero (norm_ne_zero_iff.1 (hu ▸ one_ne_zero)) d.2.2.1,
    by rw [Pi.smul_apply, d.2.2.2.1, smul_smul], by
      rw [Pi.smul_apply, norm_smul, hu, one_mul, d.2.2.2.2]⟩⟩

theorem analytic_at_point_1.local_uniqueness_up_to_unit (h : LocalHolomorphicRepresentatives Λ R) (m : CompatibleLocalPotentials Λ R φ)
    (a : analytic_at_point_1 R H φ f x) (a' : analytic_at_point_1 R H φ f' x) :
    ∃ u : ℂ, ‖u‖ = 1 ∧ u • f =ᶠ[𝓝 x] f' := by
  have e := a.eventually_chart_single_eq_zero
  obtain ⟨W, q, c, a, b⟩ := a
  obtain ⟨W', q', c', a', b'⟩ := a'
  obtain ⟨d, d₁, d₂⟩ := h.rel W q W' q' a a'
  have k : ∀ᶠ z in 𝓝 x, DifferentiableAt ℂ (fun z => c' z * d z / c z) z ∧
      f' z = (c' z * d z / c z) • f z ∧ ‖f' z‖ = ‖f z‖ := by
    filter_upwards [b, b'] with z ⟨p₁, p₂, p₃, p₄, p₅⟩ ⟨r₁, r₂, r₃, r₄, r₅⟩
    refine ⟨(r₂.mul (d₁.differentiableAt
      (((h.integral_of_derivation_valuation_bounds W q a).1.inter (h.integral_of_derivation_valuation_bounds W' q' a').1).mem_nhds ⟨p₁, r₁⟩))).mul (p₂.inv p₃), by
      rw [p₄, r₄, d₂ z ⟨p₁, r₁⟩, smul_smul, smul_smul, div_mul_cancel₀ _ p₃], ?_⟩
    have := m.rel W q W' q' a a' 0 (zero_mem _) z p₁ (by rwa [add_zero])
    rw [add_zero] at this
    refine mul_right_cancel₀ (mul_pos (Real.exp_pos (φ W q z)) (Real.exp_pos (φ W' q' z))).ne' ?_
    linear_combination Real.exp (φ W q z) * r₅ - Real.exp (φ W' q' z) * p₅ +
      Real.exp (Real.pi / 2 * (period_pairing_1 H z z).re) * this
  have n : ∀ᶠ z in 𝓝 x, ‖c' z * d z / c z‖ = 1 := by
    filter_upwards [k.eventually_nhds, e] with z p₁ p₂
    refine tendsto_nhds_unique_of_frequently_eq p₁.self_of_nhds.1.continuousAt.norm
      tendsto_const_nhds (((p₂.frequently_ne_zero_of_local_rep h).and_eventually p₁).mono fun y r => ?_)
    have := r.2.2.2
    rwa [r.2.2.1, norm_smul, mul_eq_right₀ (norm_ne_zero_iff.2 r.1)] at this
  refine ⟨_, n.self_of_nhds, ?_⟩
  filter_upwards [k, Complex.eventually_eq_of_isLocalMax_norm (k.mono fun _ p => p.1)
    (n.mono fun z p => (p.trans n.self_of_nhds.symm).le)] with z p₁ p₂
  rw [p₁.2.1, p₂, Pi.smul_apply]

theorem eventually_eq_on_of_preconnected (h : LocalHolomorphicRepresentatives Λ R) (m : CompatibleLocalPotentials Λ R φ)
    (U : Set (Fin g → ℂ)) (f f' x) (hU : IsPreconnected U)
    (a : ∀ y ∈ U, analytic_at_point_1 R H φ f y ∧ analytic_at_point_1 R H φ f' y) (hx : x ∈ U)
      (e : f =ᶠ[𝓝 x] f') :
    ∀ y ∈ U, f =ᶠ[𝓝 y] f' := by
  refine hU.subset_of_closure_inter_subset (u := {y | f =ᶠ[𝓝 y] f'})
    (isOpen_iff_mem_nhds.2 fun y b => b.eventually_nhds) ⟨x, hx, e⟩ fun y ⟨b, c⟩ => ?_
  obtain ⟨u, -, d⟩ := (a y c).1.local_uniqueness_up_to_unit h m (a y c).2
  obtain ⟨z, p₁, p₂, p₃⟩ := ((mem_closure_iff_frequently.1 b).and_eventually
    (d.eventually_nhds.and (a y c).1.eventually_chart_single_eq_zero)).exists
  obtain ⟨w, r₁, r₂, r₃⟩ :=
    ((p₃.frequently_ne_zero_of_local_rep h).and_eventually (Filter.Eventually.and p₁ p₂)).exists
  obtain rfl : u = 1 := smul_left_injective ℂ r₁ (by simpa using r₃.trans r₂.symm)
  simpa using d

omit [Fintype I] in
theorem period_pairing_add_re (h : H.IsHermitian) (z l : Fin g → ℂ) :
    (period_pairing_1 H (z + l) (z + l)).re = (period_pairing_1 H z z).re + 2 *
      (period_pairing_1 H z l + period_pairing_1 H l l / 2).re := by
  have : period_pairing_1 H l z = star (period_pairing_1 H z l) := by
    rw [period_pairing_1, period_pairing_1, star_dotProduct, star_mulVec, h.eq, dotProduct_mulVec]
  have e : period_pairing_1 H (z + l) (z + l) = period_pairing_1 H z z + period_pairing_1 H z l +
    period_pairing_1 H l z + period_pairing_1 H l l := by
    simp only [period_pairing_1, star_add, mulVec_add, add_dotProduct, dotProduct_add]
    ring
  rw [e, this]
  simp
  ring

end

theorem LocalHolomorphicRepresentatives.exists_hermitian_theta_law_of_local_frames (h : LocalHolomorphicRepresentatives Λ R) (k : is_full_lattice Λ) :
    ∃ H ϑ, HermitianThetaLaw Λ H ϑ ∧ ∀ W q, R W q →
    ∀ z ∈ W, ∃ c : ℂ, c ≠ 0 ∧ ϑ z = c • q z := by
  obtain ⟨φ, H, m, hH, fl⟩ := h.exists_local_holomorphic_potential k
  obtain ⟨ϑ, theta_pos_1⟩ := exists_global_of_local (L := analytic_at_point_1 R H φ)
    (fun f f' x ⟨W, q, c, a, b⟩ e => ⟨W, q, c, a, (b.and e).mono fun z d => d.2 ▸ d.1⟩)
    (fun f f' x a a' => (a'.local_uniqueness_up_to_unit h m a).elim fun u b =>
      ⟨_, fun y d => d.smul b.1, b.2⟩)
    (eventually_eq_on_of_preconnected h m) fun x => by
      obtain ⟨W, q, a, b⟩ := h.ex x
      obtain ⟨f, hf⟩ := fl W q b x a
      refine ⟨fun z => Complex.exp (-f z) • q z, analytic_at_point_1.eventually_chart_single_eq_zero ⟨W, q, fun z =>
        Complex.exp (-f z), b, ?_⟩⟩
      filter_upwards [hf, (h.integral_of_derivation_valuation_bounds W q b).1.mem_nhds a] with z c d
      refine ⟨d, c.1.neg.cexp, Complex.exp_ne_zero _, rfl, ?_⟩
      rw [norm_smul, Complex.norm_exp, c.2, mul_right_comm, ← Real.exp_add]
      simp
  refine ⟨H, ϑ, ⟨hH, fun x => ?_, fun l hl => ?_⟩, fun W q a z hz => ?_⟩
  · obtain ⟨W, q, c, a, b⟩ := theta_pos_1 x
    obtain ⟨d, e, -⟩ := h.integral_of_derivation_valuation_bounds W q a
    exact (b.self_of_nhds.2.1.smul (e.differentiableAt
      (d.mem_nhds b.self_of_nhds.1))).congr_of_eventuallyEq
      (b.mono fun z p => p.2.2.2.1)
  · have a : ∀ x, analytic_at_point_1 R H φ (fun z =>
      Complex.exp (-(Real.pi * (period_pairing_1 H z l + period_pairing_1 H l l / 2))) •
        ϑ (z + l)) x := fun x => by
      obtain ⟨W, q, c, a, b⟩ := theta_pos_1 (x + l)
      refine ⟨_, _, fun z =>
        Complex.exp (-(Real.pi * (period_pairing_1 H z l + period_pairing_1 H l l / 2))) * c (z + l),
        h.eve_101 l hl W q a, ?_⟩
      filter_upwards [(continuous_add_const l).continuousAt.tendsto.eventually b]
        with z ⟨p₁, p₂, p₃, p₄, p₅⟩
      refine ⟨p₁, DifferentiableAt.mul (by
        simp only [period_pairing_1, dotProduct, mulVec]
        fun_prop) (p₂.comp z (differentiableAt_id.add_const l)),
        mul_ne_zero (Complex.exp_ne_zero _) p₃, by rw [p₄, smul_smul], ?_⟩
      have := m.rel _ _ W q (h.eve_101 l hl W q a) a l hl z p₁ p₁
      rw [period_pairing_add_re hH, mul_add, Real.exp_add] at p₅
      rw [norm_smul, Complex.norm_exp, Complex.neg_re, Complex.re_ofReal_mul, Real.exp_neg]
      by_cases e : ‖q (z + l)‖ = 0
      · rw [p₄, norm_smul, e]
        simp
      rw [mul_right_cancel₀ e this, mul_assoc, p₅,
        show Real.pi / 2 * (2 * (period_pairing_1 H z l + period_pairing_1 H l l / 2).re) =
        Real.pi * (period_pairing_1 H z l + period_pairing_1 H l l / 2).re by ring]
      field_simp
    obtain ⟨u, b, c⟩ := (theta_pos_1 0).local_uniqueness_up_to_unit h m (a 0)
    refine ⟨u, b, fun z => ?_⟩
    have := (eventually_eq_on_of_preconnected h m Set.univ _ _ 0 isPreconnected_univ (fun y _ =>
      ⟨(theta_pos_1 y).smul b, a y⟩) trivial c
      z trivial).self_of_nhds
    rw [mul_comm, mul_smul, ← Pi.smul_apply u ϑ z, this, smul_smul, ← Complex.exp_add,
      add_neg_cancel, Complex.exp_zero, one_smul]
  · obtain ⟨W', q', c, a', b⟩ := theta_pos_1 z
    obtain ⟨p₁, -, p₃, p₄, -⟩ := b.self_of_nhds
    obtain ⟨d, -, d₂⟩ := h.rel W q W' q' a a'
    obtain ⟨d', -, d₃⟩ := h.rel W' q' W q a' a
    by_cases e : q' z = 0
    · exact ⟨1, one_ne_zero, by simp [p₄, d₃ z ⟨p₁, hz⟩, e]⟩
    · exact ⟨c z * d z, mul_ne_zero p₃ (left_ne_zero_of_smul (d₂ z ⟨hz, p₁⟩ ▸ e)), by
        rw [p₄, d₂ z ⟨hz, p₁⟩, smul_smul]⟩

end ExplicitBounds_1.SchemeDifferential_1

end

section

section
open ExplicitBounds_1.AbelianVariety_1 ExplicitBounds_1.torsion_conjecture ExplicitBounds_1.AnalyticDifferentials_1 ExplicitBounds_1.SchemeModel ExplicitBounds_1.ArithmeticLinearAlgebra
namespace ExplicitBounds_1.SchemeDifferential_1

open CategoryTheory AlgebraicGeometry Matrix Filter Topology
variable {g : ℕ} {I : Type} [Fintype I] {Λ : AddSubgroup (Fin g → ℂ)}
  {R : Set (Fin g → ℂ) → ((Fin g → ℂ) → I → ℂ) → Prop} {Ω H N : Matrix (Fin g) (Fin g) ℂ}
  {s : Matrix (Fin g) (Fin g) ℤ} {M : padic_galois_group} {e : rational_alg_closure →+* ℂ} {B : ProperIntegralVariety M}
    {w : B.X ⟶ B.X}
  {j : period_coordinate_space (Fin g) →+ variety_base_change B (e.comp (algebraMap M rational_alg_closure))} {σ : RingAut ℂ}
section
open Filter Topology
variable {i : M →+* ℂ} {U : B.X.left.Opens} {t : Fin g → Γ(B.X.left, U)} {u}
  (hu : AbelianExponentialMap (σ := i) t u)
include hu

theorem frequently_mem_open_preimage {O : B.X.left.Opens} (hO : (O : Set B.X.left).Nonempty)
    (z : Fin g → ℂ) :
    ∃ᶠ w in 𝓝 z, ⊤ ≤ (u w).point_morphism ⁻¹ᵁ O := by
  by_contra k
  have op : IsOpen {z | ∀ᶠ w in 𝓝 z, ¬ ⊤ ≤ (u w).point_morphism ⁻¹ᵁ O} :=
    isOpen_setOfPred_eventually_nhds
  have cl : IsClosed {z | ∀ᶠ w in 𝓝 z, ¬ ⊤ ≤ (u w).point_morphism ⁻¹ᵁ O} := by
    refine isClosed_of_closure_subset fun x hx => ?_
    obtain ⟨W, hW, tez_100, -⟩ := exists_isAffineOpen_mem_and_subset (X := B.X.left) (U := ⊤)
      (x := (u x).point_morphism default) trivial
    obtain ⟨ε, ε0, hε⟩ := Metric.isOpen_iff.1 (hu.integral_of_derivation_valuation_bounds W 0).1 x (top_le_preimage_iff.2 tez_100)
    obtain ⟨y, mixed_anticommutator_eq_scaled_delta, y2⟩ := mem_closure_iff.1 hx _ Metric.isOpen_ball (Metric.mem_ball_self ε0)
    refine Eventually.mono (Metric.ball_mem_nhds x ε0) fun v wed_100 c => ?_
    obtain ⟨s, s1, s2⟩ :=
      hW.exists_basicOpen_le ⟨_, top_le_preimage_iff.1 c⟩ (top_le_preimage_iff.1 (hε wed_100))
    refine (preimage_basic_open_iff_section_ne_zero (hε wed_100) s).1 (top_le_preimage_iff.2 s2)
      ((analytic_on_nhd_of_differentiable_on_2 Metric.isOpen_ball
      ((hu.integral_of_derivation_valuation_bounds W s).2.mono hε)).eqOn_zero_of_preconnected_of_eventuallyEq_zero
        (convex_ball _ _).isPreconnected mixed_anticommutator_eq_scaled_delta ?_ wed_100)
    filter_upwards [y2, Metric.isOpen_ball.mem_nhds mixed_anticommutator_eq_scaled_delta] with w a b
    exact by_contra fun e => a fun q hq =>
      s1 ((preimage_basic_open_iff_section_ne_zero (hε b) s).2 e hq)
  have := (IsClopen.eq_univ ⟨cl, op⟩ ⟨z, not_frequently.1 k⟩).ge
  obtain ⟨_, ⟨P, rfl⟩, p⟩ :=
    finite_type_point_range i B.X Set.univ O isClosed_univ O.2 (by simpa using hO)
  obtain ⟨w, hw⟩ := hu.surj (Additive.ofMul P)
  refine Eventually.self_of_nhds (this (Set.mem_univ w)) (top_le_preimage_iff.2 ?_)
  rw [hw]
  exact (p ⟨_, rfl⟩).2

theorem exists_local_vector_quotient (x : Fin g → ℂ) :
    ∃ (V : Set (Fin g → ℂ)) (b : (Fin g → ℂ) → ℂ)
    (p : (Fin g → ℂ) → Fin g → ℂ), IsOpen V ∧ x ∈ V ∧
    DifferentiableOn ℂ b V ∧ DifferentiableOn ℂ p V ∧ (∀ z ∈ V, ∃ᶠ w in 𝓝 z, b w ≠ 0) ∧
    ∀ z ∈ V, b z ≠ 0 → ⊤ ≤ (u z).point_morphism ⁻¹ᵁ U ∧ p z = b z • fun k =>
      sectionValue_1 (u z).point_morphism U (t k) := by
  have : IsIntegral B.X.left := GeometricallyIntegral.isIntegral_of_subsingleton B.X.hom
  obtain ⟨W, hW, tez_100, -⟩ := exists_isAffineOpen_mem_and_subset (X := B.X.left) (U := ⊤)
    (x := (u x).point_morphism default) trivial
  obtain ⟨q, bracket_quadratic_form_le, definable_formula_exists_arrays⟩ :=
    nonempty_preirreducible_inter W.2 U.2 ⟨_, tez_100⟩ ⟨_, top_le_preimage_iff.1 hu.mem⟩
  obtain ⟨s, s1, s2⟩ := hW.exists_basicOpen_le (V := U) ⟨q, definable_formula_exists_arrays⟩ bracket_quadratic_form_le
  have := hW.isLocalization_basicOpen s
  choose n p hp using fun k => IsLocalization.Away.surj s
    (B.X.left.presheaf.map (homOfLE s1).op (t k))
  have o := (hu.integral_of_derivation_valuation_bounds W 0).1
  refine ⟨_, fun z => sectionValue_1 (u z).point_morphism W s ^ (∑ k, n k + 1), fun z k =>
    sectionValue_1 (u z).point_morphism W (p k) *
    sectionValue_1 (u z).point_morphism W s ^ (∑ k, n k + 1 - n k), o, top_le_preimage_iff.2 tez_100,
      (hu.integral_of_derivation_valuation_bounds W s).2.pow _,
    differentiableOn_pi.2 fun k => (hu.integral_of_derivation_valuation_bounds W _).2.mul ((hu.integral_of_derivation_valuation_bounds W s).2.pow _), fun z hz =>
      (frequently_mem_open_preimage hu ⟨q, s2⟩ z).mono fun w hw => pow_ne_zero _
        ((preimage_basic_open_iff_section_ne_zero (fun a ha => B.X.left.basicOpen_le s (hw ha)) s).1
          hw), fun z hz h0 => ?_⟩
  have h1 := (preimage_basic_open_iff_section_ne_zero hz s).2 (ne_zero_pow (Nat.succ_ne_zero _) h0)
  refine ⟨fun a ha => s1 (h1 ha), funext fun k => ?_⟩
  have := congrArg (eval_sections_at_point _ h1) (hp k)
  rw [map_mul, map_pow, ← section_value_eq_restriction, ← section_value_eq_restriction, ← section_value_eq_restriction,
    section_value_restrict_3 s1 h1] at this
  erw [section_value_restrict_3 (B.X.left.basicOpen_le s) h1,
    section_value_restrict_3 (B.X.left.basicOpen_le s) h1] at this
  beta_reduce
  rw [← this, mul_assoc, ← pow_add,
    Nat.add_sub_of_le ((Finset.single_le_sum (fun _ _ => Nat.zero_le _)
    (Finset.mem_univ k)).trans (Nat.le_succ _)), mul_comm]
  rfl

end

theorem abelian_exponential_base_change {i : M →+* ℂ} {U : B.X.left.Opens} {t : Fin g →
    Γ(B.X.left, U)} {u}
    (hu : AbelianExponentialMap (σ := i) t u) (k : is_full_lattice Λ) (h₁ : Λ ≤ u.ker) {y : (Fin g → ℂ) →
      Fin 2 → ℂ}
    (hy : Differentiable ℂ y) (h₂ : ∀ l ∈ Λ, ∃ c : (Fin g → ℂ) → ℂ, Continuous c ∧
      ∀ z, y (z + l) = c z • y z) : ∃ Q : MvPolynomial (Option (Fin g)) ℂ, Q ≠ 0 ∧ ∀ z,
      ⊤ ≤ (u z).point_morphism ⁻¹ᵁ U → y z 0 ≠ 0 → MvPolynomial.eval
        (fun o => o.elim (y z 1 / y z 0) fun i =>
          sectionValue_1 (u z).point_morphism U (t i)) Q = 0 := by
  have : DiscreteTopology Λ.toIntSubmodule := k.1
  have : IsZLattice ℝ Λ.toIntSubmodule := ⟨k.2⟩
  let b := Module.Free.chooseBasis ℤ Λ.toIntSubmodule
  refine HolomorphicCoordinateData.exists_coordinate_ratio_relation (A := {z | ⊤ ≤ (u z).point_morphism ⁻¹ᵁ U})
    (D := closure (ZSpan.fundamentalDomain (b.ofZLatticeBasis ℝ _))) (Λ := Λ)
    (τ := fun z k => sectionValue_1 (u z).point_morphism U (t k))
    ⟨(hu.integral_of_derivation_valuation_bounds U 0).1, (ZSpan.fundamentalDomain_isBounded _).isCompact_closure,
      differentiableOn_pi.2 fun k => (hu.integral_of_derivation_valuation_bounds U _).2, hy, fun z => ?_, fun l hl => ?_,
        exists_local_vector_quotient hu⟩
    (by simp)
  · refine ⟨_, ?_, subset_closure (ZSpan.fract_mem_fundamentalDomain (b.ofZLatticeBasis ℝ _) z)⟩
    exact (b.ofZLatticeBasis_span ℝ).le (ZSpan.floor (b.ofZLatticeBasis ℝ _) z).2
  · obtain ⟨c, c1, c2⟩ := h₂ l hl
    refine ⟨c, c1, fun z => ?_⟩
    have e : u (z + l) = u z := by rw [map_add, h₁ hl, add_zero]
    exact ⟨by simp only [Set.mem_ofPred_eq, e], by simp only [e], c2 z⟩

end ExplicitBounds_1.SchemeDifferential_1

end

section
open ExplicitBounds_1.AbelianVariety_1 ExplicitBounds_1.torsion_conjecture ExplicitBounds_1.AnalyticDifferentials_1 ExplicitBounds_1.SchemeModel ExplicitBounds_1.ArithmeticLinearAlgebra
namespace ExplicitBounds_1.SchemeDifferential_1

open CategoryTheory AlgebraicGeometry Matrix Filter Topology
open scoped ComplexOrder
variable {g : ℕ} {I : Type} [Fintype I] {Λ : AddSubgroup (Fin g → ℂ)}
  {R : Set (Fin g → ℂ) → ((Fin g → ℂ) → I → ℂ) → Prop} {Ω H N : Matrix (Fin g) (Fin g) ℂ}
  {s : Matrix (Fin g) (Fin g) ℤ} {M : padic_galois_group} {e : rational_alg_closure →+* ℂ} {B : ProperIntegralVariety M}
    {w : B.X ⟶ B.X}
  {j : period_coordinate_space (Fin g) →+ variety_base_change B (e.comp (algebraMap M rational_alg_closure))} {σ : RingAut ℂ}
section
variable {i : M →+* ℂ} {U : B.X.left.Opens} {t : Fin g → Γ(B.X.left, U)} {u}
  (hu : AbelianExponentialMap (σ := i) t u)
include hu

private theorem exists_local_coordinate_quotient (k : Fin g) (x : Fin g → ℂ) :
    ∃ (V : Set (Fin g → ℂ)) (b p : (Fin g → ℂ) → ℂ),
    IsOpen V ∧ x ∈ V ∧ DifferentiableOn ℂ b V ∧ DifferentiableOn ℂ p V ∧
    (∀ z ∈ V, ∃ᶠ w in 𝓝 z, b w ≠ 0) ∧
    ∀ z ∈ V, b z ≠ 0 → ⊤ ≤ (u z).point_morphism ⁻¹ᵁ U ∧
      p z = b z * sectionValue_1 (u z).point_morphism U (t k) := by
  have : IsIntegral B.X.left := GeometricallyIntegral.isIntegral_of_subsingleton B.X.hom
  obtain ⟨W, hW, tez_100, -⟩ := exists_isAffineOpen_mem_and_subset (X := B.X.left) (U := ⊤)
    (x := (u x).point_morphism default) trivial
  obtain ⟨q, bracket_quadratic_form_le, definable_formula_exists_arrays⟩ :=
    nonempty_preirreducible_inter W.2 U.2 ⟨_, tez_100⟩ ⟨_, top_le_preimage_iff.1 hu.mem⟩
  obtain ⟨s, s1, s2⟩ := hW.exists_basicOpen_le (V := U) ⟨q, definable_formula_exists_arrays⟩ bracket_quadratic_form_le
  have := hW.isLocalization_basicOpen s
  obtain ⟨n, p, hp⟩ := IsLocalization.Away.surj s (B.X.left.presheaf.map (homOfLE s1).op (t k))
  have o := (hu.integral_of_derivation_valuation_bounds W 0).1
  refine ⟨_, fun z => sectionValue_1 (u z).point_morphism W s ^ (n + 1), fun z =>
    sectionValue_1 (u z).point_morphism W p *
    sectionValue_1 (u z).point_morphism W s, o, top_le_preimage_iff.2 tez_100, (hu.integral_of_derivation_valuation_bounds W s).2.pow _,
    (hu.integral_of_derivation_valuation_bounds W _).2.mul (hu.integral_of_derivation_valuation_bounds W s).2, fun z hz =>
      (frequently_mem_open_preimage hu ⟨q, s2⟩ z).mono fun w hw => pow_ne_zero _
        ((preimage_basic_open_iff_section_ne_zero (fun a ha => B.X.left.basicOpen_le s (hw ha)) s).1
          hw), fun z hz h0 => ?_⟩
  have h1 := (preimage_basic_open_iff_section_ne_zero hz s).2 (ne_zero_pow (Nat.succ_ne_zero _) h0)
  refine ⟨fun a ha => s1 (h1 ha), ?_⟩
  have := congrArg (eval_sections_at_point _ h1) hp
  rw [map_mul, map_pow, ← section_value_eq_restriction, ← section_value_eq_restriction, ← section_value_eq_restriction,
    section_value_restrict_3 s1 h1] at this
  erw [section_value_restrict_3 (B.X.left.basicOpen_le s) h1,
    section_value_restrict_3 (B.X.left.basicOpen_le s) h1] at this
  beta_reduce
  rw [← this]
  ring

end

def local_representative_condition (A : Set (Fin g → ℂ)) (τ : (Fin g → ℂ) → ℂ) (W : Set (Fin g → ℂ))
    (q : (Fin g → ℂ) → Fin 2 → ℂ) : Prop :=
  IsOpen W ∧ DifferentiableOn ℂ q W ∧ (∀ z ∈ W, ∃ᶠ y in 𝓝 z, q y ≠ 0) ∧
    (∀ z ∈ W, z ∈ A → q z 1 = τ z * q z 0) ∧ ∀ W₂ ⊆ W, IsOpen W₂ →
      ∀ a : (Fin g → ℂ) → Fin 2 → ℂ, DifferentiableOn ℂ a W₂ →
        (∀ z ∈ W₂, z ∈ A → a z 1 = τ z * a z 0) →
          ∃ c : (Fin g → ℂ) → ℂ, DifferentiableOn ℂ c W₂ ∧ ∀ z ∈ W₂, a z = c z • q z

theorem eq_of_frequently_ne_zero {W : Set (Fin g → ℂ)} (hW : IsOpen W) {F G b : (Fin g → ℂ) → ℂ}
    (hF : DifferentiableOn ℂ F W) (hG : DifferentiableOn ℂ G W) (hb : ∀ z ∈ W, ∃ᶠ y in 𝓝 z, b y ≠ 0)
    (h : ∀ z ∈ W, b z ≠ 0 → F z = G z) : ∀ z ∈ W, F z = G z := fun z hz =>
  tendsto_nhds_unique_of_frequently_eq (hF.continuousOn.continuousAt (hW.mem_nhds hz))
    (hG.continuousOn.continuousAt (hW.mem_nhds hz))
    (((hb z hz).and_eventually (hW.mem_nhds hz)).mono fun y hy => h y hy.2 hy.1)

private theorem periodic_meromorphic_extension {A : Set (Fin g → ℂ)} {τ : (Fin g → ℂ) →
    ℂ} (hA : IsOpen A)
    (hτ : DifferentiableOn ℂ τ A) (hp : ∀ l ∈ Λ, ∀ z, (z + l ∈ A ↔ z ∈ A) ∧ τ (z + l) = τ z)
    (hl : ∀ x, ∃ (V : Set (Fin g → ℂ)) (b p : (Fin g → ℂ) → ℂ), IsOpen V ∧ x ∈ V ∧
      DifferentiableOn ℂ b V ∧ DifferentiableOn ℂ p V ∧ (∀ z ∈ V, ∃ᶠ w in 𝓝 z, b w ≠ 0) ∧
      ∀ z ∈ V, b z ≠ 0 → z ∈ A ∧ p z = b z * τ z) : LocalHolomorphicRepresentatives Λ (local_representative_condition A τ) := by
  refine ⟨fun x => ?_, fun W q h => ⟨h.1, h.2.1, h.2.2.1⟩, fun W q W' q' h h' =>
    h.2.2.2.2 _ Set.inter_subset_left (h.1.inter h'.1) q' (h'.2.1.mono Set.inter_subset_right)
      fun z hz => h'.2.2.2.1 z hz.2, fun l hl W q ⟨h1, h2, h3, h4, h5⟩ => ?_⟩
  · obtain ⟨V, b, p, v1, v2, evr_100, p1, blm_100, def_100⟩ := hl x
    obtain ⟨W, q, p', tez_100, twm_100, analytic_tensor_entry, bracket_quadratic_form_le, definable_formula_exists_arrays, eva_104, definable_exists_finite_coefficient_data⟩ := exists_local_quotient v1 v2 p1 evr_100 (blm_100 x v2)
    have key : ∀ z ∈ W, b z ≠ 0 → p' z = τ z * q z := fun z hz h =>
      mul_right_cancel₀ h (by rw [← eva_104 z hz, (def_100 z (analytic_tensor_entry hz) h).2]; ring)
    obtain ⟨c₀, -, c2⟩ := definable_exists_finite_coefficient_data W subset_rfl tez_100 b p (evr_100.mono analytic_tensor_entry) (p1.mono analytic_tensor_entry) fun _ _ => rfl
    refine ⟨W, fun z => ![q z, p' z], twm_100, tez_100, differentiableOn_pi.2 fun i => by
      fin_cases i; exacts [bracket_quadratic_form_le, definable_formula_exists_arrays], fun z hz => ?_, fun z hz hz' => ?_, fun W₂ s o a a1 a2 => ?_⟩
    · refine ((blm_100 z (analytic_tensor_entry hz)).and_eventually (tez_100.mem_nhds hz)).mono fun y hy e => hy.1 ?_
      rw [c2 y hy.2, show q y = 0 from congrFun e 0, mul_zero]
    · exact eq_of_frequently_ne_zero (tez_100.inter hA) (definable_formula_exists_arrays.mono Set.inter_subset_left)
        ((hτ.mono Set.inter_subset_right).mul
        (bracket_quadratic_form_le.mono Set.inter_subset_left)) (fun z hz => blm_100 z (analytic_tensor_entry hz.1)) (fun z hz => key z hz.1) z
        ⟨hz, hz'⟩
    · have a0 := differentiableOn_pi.1 a1
      have s' := s.trans analytic_tensor_entry
      obtain ⟨c, c1, c2⟩ := definable_exists_finite_coefficient_data W₂ s o (a · 0) (a · 1) (a0 0) (a0 1)
        (eq_of_frequently_ne_zero o ((p1.mono s').mul (a0 0)) ((a0 1).mul (evr_100.mono s')) (fun z hz =>
          blm_100 z (s' hz))
          fun z hz h => by
            rw [a2 z hz (def_100 z (s' hz) h).1, (def_100 z (s' hz) h).2]
            ring)
      refine ⟨c, c1, fun z hz => funext fun i => ?_⟩
      fin_cases i
      · exact c2 z hz
      · exact eq_of_frequently_ne_zero o (a0 1) (c1.mul (definable_formula_exists_arrays.mono s)) (fun z hz =>
          blm_100 z (s' hz)) (fun z hz h => by
          rw [a2 z hz (def_100 z (s' hz) h).1, Pi.mul_apply, key z (s hz) h, c2 z hz]
          ring) z hz
  · have d : ∀ l : Fin g → ℂ, Differentiable ℂ (· + l) := fun l => by fun_prop
    refine ⟨h1.preimage (d l).continuous, h2.comp (d l).differentiableOn fun _ h => h,
      fun z hz => ?_, fun z hz hz' => ?_, fun W₂ s o a a1 a2 => ?_⟩
    · have := h3 _ hz
      rwa [← map_add_right_nhds, frequently_map] at this
    · exact (h4 (z + l) hz ((hp l hl z).1.2 hz')).trans (by rw [(hp l hl z).2])
    · obtain ⟨c, c1, c2⟩ := h5 ((· + -l) ⁻¹' W₂) (fun z hz => by simpa using s hz)
        (o.preimage (d _).continuous) (fun z => a (z + -l))
        (a1.comp (d _).differentiableOn fun _ h => h) fun z hz hz' => by
          rw [a2 _ hz ((hp _ (neg_mem hl) z).1.2 hz'), (hp _ (neg_mem hl) z).2]
      exact ⟨fun z => c (z + l), c1.comp (d l).differentiableOn fun z hz => by simpa using hz,
        fun z hz => by simpa using c2 (z + l) (by simpa using hz)⟩

private theorem exists_pos_semidef_period_matrix {A : Set (Fin g → ℂ)} {τ : (Fin g → ℂ) →
    ℂ} (hA : IsOpen A)
    (hτ : DifferentiableOn ℂ τ A) (h₀ : 0 ∈ A) (h : LocalHolomorphicRepresentatives Λ (local_representative_condition A τ))
      (k : is_full_lattice Λ) :
    ∃ H : Matrix (Fin g) (Fin g) ℂ, H.PosSemidef ∧
      (∀ l ∈ Λ, ∀ l' ∈ Λ, ∃ n : ℤ, (period_pairing_1 H l l').im = n) ∧ ∀ v ∈ A, H *ᵥ v = 0 →
        τ v = τ 0 := by
  obtain ⟨H, ϑ, h1, h2⟩ := h.exists_hermitian_theta_law_of_local_frames k
  have e : ∀ z ∈ A, ϑ z 1 = τ z * ϑ z 0 := fun z hz => by
    obtain ⟨W, q, w, r⟩ := h.ex z
    obtain ⟨c, -, hc⟩ := h2 W q r z w
    simp only [hc, Pi.smul_apply, smul_eq_mul, r.2.2.2.1 z w hz]
    ring
  have f : ∃ᶠ y in 𝓝 0, ϑ y ≠ 0 := by
    obtain ⟨W, q, w, r⟩ := h.ex 0
    refine ((r.2.2.1 0 w).and_eventually (r.1.mem_nhds w)).mono fun y hy => ?_
    obtain ⟨c, c0, hc⟩ := h2 W q r y hy.2
    rw [hc]
    exact smul_ne_zero c0 hy.1
  obtain ⟨p1, p2, projection_eq_of_bracket_eq_zero⟩ := h1.theta_period_form_properties k fun c => by simp [c] at f
  refine ⟨H, p1, p2, fun v wed_100 h0 => ?_⟩
  have c : ContinuousAt (· + v) (0 : Fin g → ℂ) := by fun_prop
  have m : A ∈ 𝓝 (0 + v) := hA.mem_nhds (by rwa [zero_add])
  have := tendsto_nhds_unique_of_frequently_eq
    (ContinuousAt.comp (f := (· + v)) (hτ.continuousOn.continuousAt m) c)
    (hτ.continuousOn.continuousAt (hA.mem_nhds h₀))
    (((f.and_eventually (hA.mem_nhds h₀)).and_eventually (c m)).mono fun y ⟨⟨mixed_anticommutator_eq_scaled_delta, y2⟩, h_le_4472⟩ => by
      have a := e _ h_le_4472
      rw [projection_eq_of_bracket_eq_zero v h0, e y y2] at a
      refine (mul_right_cancel₀ (fun z => mixed_anticommutator_eq_scaled_delta (funext fun i => ?_)) a).symm
      fin_cases i
      · exact z
      · exact (e y y2).trans (by rw [z, mul_zero]; rfl))
  simpa using this

theorem conjugate_abelian_exponential {i : M →+* ℂ} {U : B.X.left.Opens} {t : Fin g → Γ(B.X.left, U)} {u}
    (hu : AbelianExponentialMap (σ := i) t u) (k : is_full_lattice u.ker) :
      ∃ H : Matrix (Fin g) (Fin g) ℂ, H.PosDef ∧
      ∀ l ∈ u.ker, ∀ l' ∈ u.ker, ∃ n : ℤ, (period_pairing_1 H l l').im = n := by
  classical
  have o := (hu.integral_of_derivation_valuation_bounds U 0).1
  choose H h1 h2 h3 using fun a : Fin g =>
    exists_pos_semidef_period_matrix o (hu.integral_of_derivation_valuation_bounds U (t a)).2 hu.mem
    (periodic_meromorphic_extension (Λ := u.ker) o (hu.integral_of_derivation_valuation_bounds U (t a)).2 (fun l hl z => by
      have : u (z + l) = u z := by rw [map_add, show u l = 0 from hl, add_zero]
      simp only [Set.mem_ofPred_eq, this, and_self]) (exists_local_coordinate_quotient hu a)) k
  have zero_free_polydisc_iff_ring_bifiltration : (∑ a, H a).PosSemidef := posSemidef_sum _ fun a _ => h1 a
  refine ⟨∑ a, H a, posDef_iff_dotProduct_mulVec.2 ⟨zero_free_polydisc_iff_ring_bifiltration.isHermitian, fun v wed_100 =>
    (zero_free_polydisc_iff_ring_bifiltration.dotProduct_mulVec_nonneg v).lt_of_ne' fun c => wed_100 ?_⟩, fun l hl l' hl' => ?_⟩
  · rw [sum_mulVec, dotProduct_sum, Finset.sum_eq_zero_iff_of_nonneg
      fun a _ => (h1 a).dotProduct_mulVec_nonneg v] at c
    have d : HasDerivAt (fun s : ℂ => s • v) v 0 := by
      simpa using (hasDerivAt_id (0 : ℂ)).smul_const v
    have d1 := HasFDerivAt.comp_hasDerivAt_of_eq 0 hu.deriv d (zero_smul _ _).symm
    have m : ∀ᶠ s : ℂ in 𝓝 0, s • v ∈ {z | ⊤ ≤ (u z).point_morphism ⁻¹ᵁ U} :=
      d.continuousAt (o.mem_nhds (by rw [zero_smul]; exact hu.mem))
    exact d1.unique ((hasDerivAt_const (0 : ℂ) fun a =>
      sectionValue_1 (u 0).point_morphism U (t a)).congr_of_eventuallyEq
      (m.mono fun s hs => funext fun a => h3 a _ hs (by
        rw [mulVec_smul, (h1 a).dotProduct_mulVec_zero_iff.1 (c a (Finset.mem_univ a)),
          smul_zero])))
  · choose n hn using fun a => h2 a l hl l' hl'
    refine ⟨∑ a, n a, ?_⟩
    simp only [period_pairing_1] at hn ⊢
    rw [sum_mulVec, dotProduct_sum, Complex.im_sum]
    simp [hn]

end ExplicitBounds_1.SchemeDifferential_1

end

end
