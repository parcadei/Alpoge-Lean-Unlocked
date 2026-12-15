module
public import P.LiftOfValuationAndNonresonance_M38405
public import P.FiberExponent_M56050
public import P.PlaneInterpolationBound_M04514

@[expose] public section

noncomputable section
namespace w_arith.AbelianHeights_1.Dual.DifferentialCoordinateSystem
open MvPolynomial Filter Topology

theorem eq_zero_of_vanishing_on_open {X : Type} [NormedAddCommGroup X] [NormedSpace ℂ X] {f : X → ℂ}
    (hf : Differentiable ℂ f) {V : Set X} (hV : IsOpen V) (eva_108 : V.Nonempty) (h0 : ∀ z ∈ V, f z = 0)
    (z : X) : f z = 0 := by
  obtain ⟨z₀, hz₀⟩ := eva_108
  set φ : ℂ → ℂ := fun t => f (z₀ + t • (z - z₀)) with hφ
  have hd : Differentiable ℂ φ := hf.comp (by fun_prop)
  have han : AnalyticOnNhd ℂ φ Set.univ := fun t _ => hd.analyticAt t
  have hcont : Continuous fun t : ℂ => z₀ + t • (z - z₀) := by fun_prop
  have exi_115 : φ =ᶠ[𝓝 0] 0 := by
    have : (fun t : ℂ => z₀ + t • (z - z₀)) ⁻¹' V ∈ 𝓝 (0 : ℂ) :=
      hcont.continuousAt.preimage_mem_nhds (by simpa using hV.mem_nhds hz₀)
    filter_upwards [this] with t ht
    exact h0 _ ht
  have := han.eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_univ (Set.mem_univ 0) exi_115
    (Set.mem_univ 1)
  simpa [hφ] using this

theorem eventually_nonzero_or_identically_zero {X κ : Type} [NormedAddCommGroup X] [NormedSpace ℂ X] [Countable κ]
    (f : κ → X → ℂ) (hf : ∀ k, Differentiable ℂ (f k)) :
    ∀ᶠ z in residual X, ∀ k, (∀ w, f k w = 0) ∨ f k z ≠ 0 := by
  refine eventually_countable_forall.2 fun k => ?_
  by_cases h : ∀ w, f k w = 0
  · exact Eventually.of_forall fun _ => Or.inl h
  refine Filter.mem_of_superset (residual_of_dense_open (s := {z | f k z ≠ 0}) ?_ ?_) fun z hz => Or.inr hz
  · exact isOpen_ne_fun (hf k).continuous continuous_const
  · rw [dense_iff_inter_open]
    intro U hU eva_108
    by_contra hc
    exact h (eq_zero_of_vanishing_on_open (hf k) hU eva_108 fun z hz => by
      by_contra hz'
      exact hc ⟨z, hz, hz'⟩)

variable [Algebra base_field ℂ]

theorem differentiable_aeval_1 {X ι : Type} [NormedAddCommGroup X] [NormedSpace ℂ X] (f : ι → X → ℂ)
    (hf : ∀ i, Differentiable ℂ (f i)) (Q : MvPolynomial ι base_field) :
    Differentiable ℂ fun w => aeval (fun i => f i w) Q := by
  induction Q using MvPolynomial.induction_on with
  | C a => simp only [aeval_C]; exact differentiable_const _
  | add p q hp hq => simp only [map_add]; exact hp.add hq
  | mul_X p i hp => simp only [map_mul, aeval_X]; exact hp.mul (hf i)

omit [Algebra base_field ℂ]

theorem base_field_countable : Countable base_field :=
  Cardinal.mk_le_aleph0_iff.1 ((Algebra.IsAlgebraic.cardinalMk_le_max ℚ base_field).trans (by simp))

theorem countable_mv_polynomial {σ : Type} [Countable σ] : Countable (MvPolynomial σ base_field) := by
  haveI := base_field_countable
  exact Cardinal.mk_le_aleph0_iff.1 (MvPolynomial.cardinalMk_le_max.trans
    (max_le (max_le Cardinal.mk_le_aleph0 Cardinal.mk_le_aleph0) le_rfl))

theorem exists_ratio_of_linear_combinations {E σ : Type} [Field E] [Algebra base_field E] (x : σ → E)
    (hx : IntermediateField.adjoin base_field (Set.range x) = ⊤) (y : E) :
    ∃ P Q : MvPolynomial σ base_field, y = aeval x P / aeval x Q := by
  have hy : y ∈ IntermediateField.adjoin base_field (Set.range x) := hx ▸ IntermediateField.mem_top
  obtain ⟨r, hr, s, hs, rfl⟩ := IntermediateField.mem_adjoin_iff_div.1 hy
  rw [Algebra.adjoin_range_eq_range_aeval] at hr hs
  obtain ⟨P, rfl⟩ := hr
  obtain ⟨Q, rfl⟩ := hs
  exact ⟨P, Q, rfl⟩

theorem exists_fraction_of_mem_adjoin_range {σ : Type} [Algebra base_field ℂ] (φ : MvPolynomial σ base_field →ₐ[base_field] ℂ) {b : ℂ}
    (hb : b ∈ IntermediateField.adjoin base_field (Set.range φ)) : ∃ A B, b = φ A / φ B := by
  obtain ⟨r, hr, s, hs, rfl⟩ := IntermediateField.mem_adjoin_iff_div.1 hb
  rw [← AlgHom.coe_range, Algebra.adjoin_eq] at hr hs
  obtain ⟨A, rfl⟩ := hr
  obtain ⟨B, rfl⟩ := hs
  exact ⟨A, B, rfl⟩

theorem countable_of_finitely_generated {E σ : Type} [Field E] [Algebra base_field E] [Finite σ] (x : σ → E)
    (hx : IntermediateField.adjoin base_field (Set.range x) = ⊤) : Countable E := by
  haveI : Countable (MvPolynomial σ base_field) := countable_mv_polynomial
  refine Function.Surjective.countable
    (f := fun exists_coordinate_slice_degree_lt_three : MvPolynomial σ base_field × MvPolynomial σ base_field => aeval x exists_coordinate_slice_degree_lt_three.1 / aeval x exists_coordinate_slice_degree_lt_three.2) fun y => ?_
  obtain ⟨P, Q, rfl⟩ := exists_ratio_of_linear_combinations x hx y
  exact ⟨(P, Q), rfl⟩

theorem exists_evaluation_of_ker_eq [Algebra base_field ℂ] {E σ : Type} [Field E] [Algebra base_field E] (x : σ → E)
    (hx : IntermediateField.adjoin base_field (Set.range x) = ⊤) (φ : MvPolynomial σ base_field →ₐ[base_field] ℂ)
    (h : ∀ P, aeval x P = 0 ↔ φ P = 0) : ∃ ev : E →ₐ[base_field] ℂ, ∀ P, ev (aeval x P) = φ P := by
  set I := RingHom.ker (aeval x : MvPolynomial σ base_field →ₐ[base_field] E)
  let e : MvPolynomial σ base_field ⧸ I →+* E := Ideal.Quotient.lift I (aeval x).toRingHom fun a ha => ha
  let f : MvPolynomial σ base_field ⧸ I →+* ℂ := Ideal.Quotient.lift I φ.toRingHom fun a ha => (h a).1 ha
  have he : Function.Injective e := by
    refine (injective_iff_map_eq_zero e).2 fun a ha => ?_
    obtain ⟨P, rfl⟩ := Ideal.Quotient.mk_surjective a
    exact Ideal.Quotient.eq_zero_iff_mem.2 (RingHom.mem_ker.2 ha)
  have hf : Function.Injective f := by
    refine (injective_iff_map_eq_zero f).2 fun a ha => ?_
    obtain ⟨P, rfl⟩ := Ideal.Quotient.mk_surjective a
    exact Ideal.Quotient.eq_zero_iff_mem.2 (RingHom.mem_ker.2 ((h P).2 ha))
  letI : Algebra (MvPolynomial σ base_field ⧸ I) E := e.toAlgebra
  haveI : FaithfulSMul (MvPolynomial σ base_field ⧸ I) E := (faithfulSMul_iff_algebraMap_injective _ _).2 he
  haveI : IsFractionRing (MvPolynomial σ base_field ⧸ I) E := IsFractionRing.of_field (R := _) (K := E) fun y => by
    obtain ⟨P, Q, rfl⟩ := exists_ratio_of_linear_combinations x hx y
    exact ⟨Ideal.Quotient.mk I P, Ideal.Quotient.mk I Q, rfl⟩
  let ev : E →+* ℂ := IsFractionRing.lift hf
  have exi_115 : ∀ P, ev (aeval x P) = φ P := fun P =>
    IsFractionRing.lift_algebraMap (K := E) hf (Ideal.Quotient.mk I P)
  refine ⟨⟨ev, fun a => ?_⟩, exi_115⟩
  have := exi_115 (MvPolynomial.C a)
  rw [aeval_C, show φ (C a) = algebraMap base_field ℂ a from φ.commutes a] at this
  exact this

theorem support_weight_le_total_degree {ι B R : Type} [Fintype ι] [DecidableEq B] [CommSemiring R] (β : ι → B)
    (b : B) {P : MvPolynomial ι R} {m : ι →₀ ℕ} (hm : m ∈ P.support) : fiber_exponent β b m ≤ P.totalDegree := by
  refine le_trans ?_ (le_totalDegree hm)
  rw [Finsupp.sum_fintype _ _ (fun _ => rfl)]
  exact Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)

variable [Algebra base_field ℂ] {g M : ℕ}

def period_derivative_value (M : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ) {J : Type} (w : J → Fin g → ℂ)
    (p : J × Der_100 g M) : ℂ :=
  the_102 M τ (w p.1) p.2

def theta_parameter_condition_1 (M : ℕ) (τ : Matrix (Fin g) (Fin g) ℂ) {J : Type} (z : J → Fin g → ℂ) : Prop :=
  ∀ Q : MvPolynomial (J × Der_100 g M) base_field, (∀ w, aeval (period_derivative_value M τ w) Q = 0) ∨
    aeval (period_derivative_value M τ z) Q ≠ 0

def evaluation_coordinate (hM : 0 < M) (τ : Matrix (Fin g) (Fin g) ℂ) (w : Fin g → ℂ) (c : Der_100 g M) : ℂ :=
  the_102 M τ w c / the_102 M τ w (standard_derivation_conditions hM)

theorem eventually_residual_theta_condition {J : Type} [Fintype J] (τ : Matrix (Fin g) (Fin g) ℂ)
    (hd : ∀ c : Der_100 g M, Differentiable ℂ fun z => the_102 M τ z c) :
    ∀ᶠ z in residual (J → Fin g → ℂ), theta_parameter_condition_1 M τ z := by
  haveI : Countable (MvPolynomial (J × Der_100 g M) base_field) := countable_mv_polynomial
  have hp : ∀ p : J × Der_100 g M, Differentiable ℂ fun w : J → Fin g → ℂ => period_derivative_value M τ w p :=
    fun p => by
      have h1 : Differentiable ℂ fun w : J → Fin g → ℂ => w p.1 := differentiable_apply p.1
      exact (hd p.2).comp h1
  exact eventually_nonzero_or_identically_zero (fun Q w => aeval (period_derivative_value M τ w) Q) fun Q =>
    differentiable_aeval_1 (X := J → Fin g → ℂ) (fun p w => period_derivative_value M τ w p) hp Q

theorem theta_parameter_condition_1.theta_value_ne_zero_of_exists {τ : Matrix (Fin g) (Fin g) ℂ} {J : Type} {z : J → Fin g → ℂ}
    (hz : theta_parameter_condition_1 M τ z) {c : Der_100 g M} (hc : ∃ w, the_102 M τ w c ≠ 0) (j : J) :
    the_102 M τ (z j) c ≠ 0 := by
  rcases hz (X (j, c)) with h | h
  · obtain ⟨w, hw⟩ := hc
    exact absurd (by simpa [period_derivative_value] using h fun _ => w) hw
  · simpa [period_derivative_value] using h

theorem mem_period_ideal_iff {τ : Matrix (Fin g) (Fin g) ℂ} (P : MvPolynomial (Der_100 g M) base_field) :
    P ∈ period_relation_ideal base_field (algebraMap base_field ℂ) τ M ↔ ∀ w, aeval (fun c => the_102 M τ w c) P = 0 := by
  rw [mem_theta_ideal_iff]
  simp only [eval_map, aeval_def]

end w_arith.AbelianHeights_1.Dual.DifferentialCoordinateSystem
