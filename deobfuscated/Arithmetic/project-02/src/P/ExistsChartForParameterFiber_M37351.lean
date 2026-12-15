import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
import Mathlib.Analysis.Analytic.Polynomial
import Mathlib.Analysis.CStarAlgebra.Classes
import Mathlib.Analysis.Convex.Contractible
import Mathlib.NumberTheory.Height.NumberField
import Mathlib.RingTheory.MvPowerSeries.Basic
import P.ContDiffClmApplyOfContDiff_M27631

section

namespace ArithmeticAnalysis

open Complex MvPolynomial Height Module

variable {σ : Type} [Fintype σ]

noncomputable def prod_units_zpow (d : σ →₀ ℕ) (ξ : σ → ℂ) : ℂ := exp (Real.pi * I * ∑ j, d j * ξ j)

def has_fourier_expansion_2 (H : Set (σ → ℂ)) (a : MvPowerSeries σ ℂ) (F : (σ → ℂ) → ℂ) : Prop :=
  ∀ ξ ∈ H, HasSum (fun d => MvPowerSeries.coeff d a * prod_units_zpow d ξ) (F ξ)

def ele_100 {K : Type} [CommRing K] (n : ℕ) (z : K) : Prop :=
  ∃ l : Multiset K, l.card ≤ n ∧ (∀ ζ ∈ l, IsOfFinOrder ζ) ∧ l.sum = z

def has_bounded_polynomial_representation_1 (H : Set (σ → ℂ)) (B : ℕ) (F : (σ → ℂ) → ℂ) : Prop :=
  ∃ a, has_fourier_expansion_2 H a F ∧ ∀ d, ele_100 ((d.degree + 2) ^ B) (MvPowerSeries.coeff d a)

structure System (σ ι S : Type) [Fintype σ] [Fintype ι] [Fintype S] (B : ℕ) where
  domain : Set (σ → ℂ)
  reduced : Set (σ → ℂ)
  value : S → (σ → ℂ) → ι → ℂ
  pos : 0 < B
  card_sym_square_le : Fintype.card σ ≤ B
  finite_and_card_torsion_phase_le : Fintype.card S ≤ B
  isOpen : IsOpen domain
  isPreconnected : IsPreconnected domain
  differential_identity : reduced ⊆ domain
  sub_add_mem_lattice_of_weierstrass_eq : ∀ ξ ∈ domain, ∀ t : ℂ, 0 ≤ t.im → (fun j => ξ j + t) ∈ domain
  exists_bound_on_forms : ∀ s i, has_bounded_polynomial_representation_1 domain B fun ξ => value s ξ i
  conjugate : ∀ s s', ∀ ξ ∈ domain, ∃ coordinate_values ∈ domain, ∃ c : ℂ, c ≠ 0 ∧ value s ξ = c • value s' coordinate_values
  reduce : ∀ s, ∀ ξ ∈ domain, ∃ s', ∃ coordinate_values ∈ reduced, ∃ c : ℂ, c ≠ 0 ∧ value s ξ = c • value s' coordinate_values
  lower : ∀ ξ ∈ reduced, ∀ t : ℂ, t.im = -1 / B →
    (fun j => ξ j + t) ∈ domain ∧ ∀ s, ‖value s fun j => ξ j + t‖ ≤ B * ‖value s ξ‖

namespace System

variable {ι S κ : Type} [Fintype ι] [Fintype S] [Fintype κ] {B : ℕ} (X : System σ ι S B)

def con_100 : Set (ι → ℂ) := {p | ∃ s, ∃ ξ ∈ X.domain, ∃ c : ℂ, c ≠ 0 ∧ p = c • X.value s ξ}

def Dominates_1 (y : κ → ι) (f : ι) : Prop := ∀ s, ∀ δ > (0 : ℝ), ∃ K, IsCompact K ∧ K ⊆ X.domain ∧
  (∀ ξ ∈ K, X.value s ξ ∘ y ≠ 0) ∧ ∀ ξ ∈ X.reduced, δ * ‖X.value s ξ ∘ y‖ ≤ ‖X.value s ξ f‖ → ξ ∈ K

def admissible_index_map (y : κ → ι) : Prop := ∀ s, ∀ ξ ∈ X.reduced, ∀ (c : ℂ) (v : σ → ℂ),
  (∀ l, HasDerivAt (fun t : ℂ => X.value s (ξ + t • v) (y l)) (c * X.value s ξ (y l)) 0) → v = 0

end System

def coordinate_power_condition : Prop :=
  ∀ (σ ι S : Type) [Fintype σ] [Fintype ι] [Fintype S] (B : ℕ) (X : System σ ι S B)
  (L : (ι → ℂ) →ₗ[ℂ] (Option (Option σ) → ℂ)), ∃ P : MvPolynomial (Option (Option σ)) ℂ, P ≠ 0 ∧
    P.IsHomogeneous (polynomial_size_majorant B) ∧ ∀ p ∈ X.con_100, eval (L p) P = 0

def exists_homogeneous_relation_on_cone : Prop := ∀ (σ ι S κ : Type) [Fintype σ] [Fintype ι] [Fintype S] [Fintype κ] (B : ℕ)
  (X : System σ ι S B) (y : κ → ι) (f : ι), X.admissible_index_map y → X.Dominates_1 y f →
    ∃ G : MvPolynomial (Option κ) ℂ, G.IsHomogeneous (polynomial_size_majorant B) ∧
      G.coeff (Finsupp.single none (polynomial_size_majorant B)) ≠ 0 ∧ ∀ p ∈ X.con_100,
        eval (fun o => p (o.elim f y)) G = 0

def cone_coordinate_log_height_comparison : Prop :=
  ∀ (σ ι S κ J : Type) [Fintype σ] [Fintype ι] [Fintype S] [Fintype κ] [Fintype J] (B : ℕ)
  (X : System σ ι S B) (y : κ → ι) (f : J → ι), Fintype.card κ ≤ B → Fintype.card J ≤ B →
    X.admissible_index_map y →
  (∀ j, X.Dominates_1 y (f j)) → ∀ (L : Type) [Field L] [NumberField L] (i : L →+* ℂ) (u : J →
    L) (w : κ → L),
    ∀ p ∈ X.con_100, ∀ α β : ℂ, α ≠ 0 → p ∘ f = α • (i ∘ u) → p ∘ y = β • (i ∘ w) →
      logHeight u ≤ logHeight w + cone_polynomial_complexity_bound B * finrank ℚ L

end ArithmeticAnalysis

end

namespace ArithmeticAnalysis.System

open MvPolynomial Filter Topology

variable {σ ι S κ : Type} [Fintype σ] [Fintype ι] [Fintype S] [Fintype κ] {B : ℕ}
    {X : System σ ι S B}
  {y : κ → ι} {f : ι}

def add_102 (X : System σ ι S B) (y : κ → ι) (f : ι) : Set (Option κ → ℂ) :=
  (fun p o => p (o.elim f y)) '' X.con_100

private def exists_chart_for_parameter_fiber (X : System σ ι S B) (y : κ → ι) (f : ι) (s : S) (x : ℂ × (σ → ℂ)) :
    Option κ → ℂ :=
  fun o => x.1 * X.value s x.2 (o.elim f y)

omit [Fintype κ] in
private theorem mem_weighted_polynomial_filtration_1 {s : S} {x : ℂ × (σ → ℂ)} (h0 : x.1 ≠ 0) (hx : x.2 ∈ X.domain) :
    exists_chart_for_parameter_fiber X y f s x ∈ X.add_102 y f :=
  ⟨x.1 • X.value s x.2, ⟨s, x.2, hx, x.1, h0, rfl⟩, rfl⟩

omit [Fintype κ] in
private theorem integral_scaling_avoid_primes {p : Option κ → ℂ} (hp : p ∈ X.add_102 y f) :
    ∃ s, ∃ x : ℂ × (σ → ℂ), x.1 ≠ 0 ∧ x.2 ∈ X.reduced ∧ exists_chart_for_parameter_fiber X y f s x = p := by
  obtain ⟨_, ⟨s, ξ, hξ, c, hc, rfl⟩, rfl⟩ := hp
  obtain ⟨s', coordinate_values, h_loc_11991, c', hc', h⟩ := X.reduce s ξ hξ
  exact ⟨s', (c * c', coordinate_values), mul_ne_zero hc hc', h_loc_11991, funext fun o => by simp [exists_chart_for_parameter_fiber, h, mul_assoc]⟩

omit [Fintype κ] in
private theorem exists_galois_period_transform {p : Option κ → ℂ} (hp : p ∈ X.add_102 y f) (s' : S) :
    ∃ x : ℂ × (σ → ℂ), x.2 ∈ X.domain ∧ exists_chart_for_parameter_fiber X y f s' x = p := by
  obtain ⟨_, ⟨s, ξ, hξ, c, -, rfl⟩, rfl⟩ := hp
  obtain ⟨coordinate_values, h_loc_11991, c', -, h⟩ := X.conjugate s s' ξ hξ
  exact ⟨(c * c', coordinate_values), h_loc_11991, funext fun o => by simp [exists_chart_for_parameter_fiber, h, mul_assoc]⟩

private theorem analytic_at_fiber_chart (ana_103 : ∀ s, AnalyticOnNhd ℂ (X.value s) X.domain) (s : S)
    {x : ℂ × (σ → ℂ)}
    (hx : x.2 ∈ X.domain) : AnalyticAt ℂ (exists_chart_for_parameter_fiber X y f s) x :=
  AnalyticAt.pi fun o => analyticAt_fst.mul
    ((analyticAt_pi_iff.1 (ana_103 s _ hx) (o.elim f y)).comp analyticAt_snd)

omit [Fintype κ] in
private theorem eventually_chart_mem_cone {s : S} {x : ℂ × (σ → ℂ)} (h0 : x.1 ≠ 0)
    (hx : x.2 ∈ X.domain) :
    ∀ᶠ z in 𝓝 x, exists_chart_for_parameter_fiber X y f s z ∈ X.add_102 y f := by
  filter_upwards [continuous_fst.continuousAt.eventually_ne h0,
    continuous_snd.continuousAt.eventually (X.isOpen.mem_nhds hx)] with z h1 h2 using mem_weighted_polynomial_filtration_1 h1
      h2

private theorem norm_chart_some (s : S) (x : ℂ × (σ → ℂ)) :
    ‖exists_chart_for_parameter_fiber X y f s x ∘ some‖ = ‖x.1‖ * ‖X.value s x.2 ∘ y‖ :=
  norm_smul x.1 (X.value s x.2 ∘ y)

omit [Fintype κ] in
private theorem norm_chart_none (s : S) (x : ℂ × (σ → ℂ)) :
    ‖exists_chart_for_parameter_fiber X y f s x none‖ = ‖x.1‖ * ‖X.value s x.2 f‖ :=
  norm_mul _ _

private theorem Dominates_1.local_factor_congruence (hf : X.Dominates_1 y f) (s : S) {ξ : σ → ℂ} (hξ : ξ ∈ X.reduced) :
    X.value s ξ ∘ y ≠ 0 := fun h => by
  obtain ⟨K, -, -, h1, h2⟩ := hf s 1 one_pos
  exact h1 ξ (h2 ξ hξ (by simp [h])) h

private theorem exists_uniform_norm_lower_bound (ana_103 : ∀ s, AnalyticOnNhd ℂ (X.value s) X.domain) (s : S)
    {K : Set (σ → ℂ)}
    (hK : IsCompact K) (hd : K ⊆ X.domain) (h : ∀ ξ ∈ K, X.value s ξ ∘ y ≠ 0) :
    ∃ m > (0 : ℝ), ∀ ξ ∈ K, m ≤ ‖X.value s ξ ∘ y‖ :=
  hK.exists_forall_le' (continuousOn_pi.2 fun l =>
    continuousOn_pi.1 ((ana_103 s).continuousOn.mono hd) (y l)).norm fun ξ hξ => norm_pos_iff.2 (h ξ hξ)

theorem exists_analytic_parametrization (ana_103 : ∀ s, AnalyticOnNhd ℂ (X.value s) X.domain)
    (hy : X.admissible_index_map y) {j : ι}
    (hf : X.Dominates_1 y j) :
    ∀ p ∈ X.add_102 y f, ∃ (φ : ℂ × (σ → ℂ) → Option κ → ℂ) (e : ℂ × (σ → ℂ)), AnalyticAt ℂ φ e ∧
      φ e = p ∧
      (∀ᶠ x in 𝓝 e, φ x ∈ X.add_102 y f) ∧ ∀ v, fderiv ℂ φ e v ∘ some = 0 → v = 0 := by
  intro p hp
  obtain ⟨s, ⟨c, ξ⟩, hc, hξ, rfl⟩ := integral_scaling_avoid_primes hp
  have hd := X.differential_identity hξ
  refine ⟨exists_chart_for_parameter_fiber X y f s, (c, ξ), analytic_at_fiber_chart ana_103 s hd, rfl, eventually_chart_mem_cone hc hd, ?_⟩
  rintro ⟨a, w⟩ wed_100
  have hg : ∀ i, HasFDerivAt (fun z => X.value s z i) (fderiv ℂ (fun z => X.value s z i) ξ) ξ :=
    fun i =>
    (analyticAt_pi_iff.1 (ana_103 s _ hd) i).differentiableAt.hasFDerivAt
  have hφ := hasFDerivAt_pi.2 fun o : Option κ => (hasFDerivAt_fst (𝕜 := ℂ) (p := (c, ξ))).mul
    ((hg (o.elim f y)).comp (c, ξ) hasFDerivAt_snd)
  have hrel : ∀ l, c * fderiv ℂ (fun z => X.value s z (y l)) ξ w + X.value s ξ (y l) * a = 0 :=
    fun l => by
    have := congrFun wed_100 l
    rw [show fderiv ℂ (exists_chart_for_parameter_fiber X y f s) (c, ξ) = _ from hφ.fderiv] at this
    simpa using this
  have hw : w = 0 := hy s ξ hξ (-a / c) w fun l => by
    have hl : HasDerivAt (fun t : ℂ => ξ + t • w) w 0 := by
      simpa using ((hasDerivAt_id (0 : ℂ)).smul_const w).const_add ξ
    have := (hg (y l)).comp_hasDerivAt_of_eq 0 hl (by simp)
    have hc' : c ≠ 0 := hc
    refine this.congr_deriv ?_
    field_simp
    linear_combination hrel l
  obtain ⟨l, hl⟩ := Function.ne_iff.1 (hf.local_factor_congruence s hξ)
  have ha : a = 0 := by simpa [hw, show X.value s ξ (y l) ≠ 0 from hl] using hrel l
  rw [ha, hw, Prod.mk_zero_zero]

theorem exists_siegel_combination_matrix (ana_103 : ∀ s, AnalyticOnNhd ℂ (X.value s) X.domain) (hy : X.admissible_index_map y)
    (hf : X.Dominates_1 y f) :
    ∀ p ∈ X.add_102 y f, ∃ (φ : ℂ × (σ → ℂ) → Option κ → ℂ) (e : ℂ × (σ → ℂ)), AnalyticAt ℂ φ e ∧
      φ e = p ∧
      (∀ᶠ x in 𝓝 e, φ x ∈ X.add_102 y f) ∧ ∀ v, fderiv ℂ φ e v ∘ some = 0 → v = 0 :=
  exists_analytic_parametrization ana_103 hy hf

theorem mem_pairing_cone_of_ne_zero (ana_103 : ∀ s, AnalyticOnNhd ℂ (X.value s) X.domain) (o : Option κ)
    (hf : X.Dominates_1 y (o.elim f y)) :
      ∀ p ∈ closure (X.add_102 y f), p o ≠ 0 → p ∈ X.add_102 y f := by
  intro p hp h0
  have hn := norm_pos_iff.2 h0
  obtain ⟨δ, hδ, h_mem_1783⟩ : ∃ δ > (0 : ℝ), δ * ‖p ∘ some‖ < ‖p o‖ :=
    ⟨‖p o‖ / (‖p ∘ some‖ + 1), by positivity, by
      rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]; nlinarith⟩
  choose K hK hd h1 h2 using fun s => hf s δ hδ
  choose m hm h_loc_22619 using fun s => exists_uniform_norm_lower_bound ana_103 s (hK s) (hd s) (h1 s)
  have hcont : Continuous fun q : Option κ → ℂ => ‖q ∘ some‖ :=
    (continuous_pi fun l => continuous_apply (some l)).norm
  have hU : IsOpen {q : Option κ → ℂ | δ * ‖q ∘ some‖ < ‖q o‖ ∧ ‖q ∘ some‖ < ‖p ∘ some‖ + 1} :=
    (isOpen_lt (continuous_const.mul hcont) (continuous_apply o).norm).inter
      (isOpen_lt hcont continuous_const)
  have hT : IsCompact (⋃ s,
    exists_chart_for_parameter_fiber X y f s '' (Metric.closedBall 0 ((‖p ∘ some‖ + 1) / m s) ×ˢ K s)) :=
    isCompact_iUnion fun s => ((isCompact_closedBall _ _).prod (hK s)).image_of_continuousOn
      fun x hx => (analytic_at_fiber_chart ana_103 s (hd s hx.2)).continuousAt.continuousWithinAt
  have hpT := closure_minimal ?_ hT.isClosed (hU.inter_closure ⟨⟨h_mem_1783, lt_add_one _⟩, hp⟩)
  · obtain ⟨s, x, hx, rfl⟩ := Set.mem_iUnion.1 hpT
    exact mem_weighted_polynomial_filtration_1 (left_ne_zero_of_mul h0) (hd s hx.2)
  · rintro q ⟨⟨tangent_size_one_of_height_axioms, rat_norm_inv_two_le_one⟩, hq⟩
    obtain ⟨s, x, hc, hx, rfl⟩ := integral_scaling_avoid_primes hq
    rw [norm_chart_some] at tangent_size_one_of_height_axioms rat_norm_inv_two_le_one
    rw [exists_chart_for_parameter_fiber, norm_mul, mul_left_comm] at tangent_size_one_of_height_axioms
    have hxK := h2 s _ hx (le_of_mul_le_mul_left tangent_size_one_of_height_axioms.le (norm_pos_iff.2 hc))
    refine Set.mem_iUnion.2 ⟨s, x, ⟨?_, hxK⟩, rfl⟩
    rw [mem_closedBall_zero_iff, le_div_iff₀ (hm s)]
    exact (mul_le_mul_of_nonneg_left (h_loc_22619 s _ hxK) (norm_nonneg _)).trans rat_norm_inv_two_le_one.le

theorem dominates_on_closure (ana_103 : ∀ s, AnalyticOnNhd ℂ (X.value s) X.domain)
    (hf : X.Dominates_1 y f) :
    ∀ p ∈ closure (X.add_102 y f), p none ≠ 0 → p ∈ X.add_102 y f :=
  mem_pairing_cone_of_ne_zero ana_103 none hf

theorem exists_lipschitz_remainder (ana_103 : ∀ s, AnalyticOnNhd ℂ (X.value s) X.domain) (hf : X.Dominates_1 y f) :
    ∃ C : ℝ, ∀ p ∈ X.add_102 y f, ‖p none‖ ≤ C * ‖p ∘ some‖ := by
  have key : ∀ s, ∃ C : ℝ, ∀ ξ ∈ X.reduced, ‖X.value s ξ f‖ ≤ C * ‖X.value s ξ ∘ y‖ := fun s => by
    obtain ⟨K, hK, hd, h1, h2⟩ := hf s 1 one_pos
    obtain ⟨m, hm, h_loc_22619⟩ := exists_uniform_norm_lower_bound ana_103 s hK hd h1
    obtain ⟨C, hC⟩ :=
      hK.exists_bound_of_continuousOn (continuousOn_pi.1 ((ana_103 s).continuousOn.mono hd) f)
    refine ⟨max 1 (|C| / m), fun ξ hξ => ?_⟩
    by_cases h : 1 * ‖X.value s ξ ∘ y‖ ≤ ‖X.value s ξ f‖
    · have h_loc_21726 := h2 ξ hξ h
      calc ‖X.value s ξ f‖ ≤ |C| / m * m := by
            rw [div_mul_cancel₀ _ hm.ne']; exact (hC ξ h_loc_21726).trans (le_abs_self C)
        _ ≤ _ := mul_le_mul (le_max_right _ _) (h_loc_22619 ξ h_loc_21726) hm.le (by positivity)
    · exact (not_le.1 h).le.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))
  choose C hC using key
  obtain ⟨D, hD⟩ := (Set.finite_range C).bddAbove
  refine ⟨D, fun p hp => ?_⟩
  obtain ⟨s, x, -, hx, rfl⟩ := integral_scaling_avoid_primes hp
  rw [norm_chart_some, norm_chart_none, mul_left_comm]
  exact mul_le_mul_of_nonneg_left ((hC s _ hx).trans
    (mul_le_mul_of_nonneg_right (hD ⟨s, rfl⟩) (norm_nonneg _))) (norm_nonneg _)

theorem eva_109 (ana_103 : ∀ s, AnalyticOnNhd ℂ (X.value s) X.domain)
    (G : MvPolynomial (Option κ) ℂ) :
    ∀ p ∈ X.add_102 y f, (∀ᶠ q in 𝓝[X.add_102 y f] p, eval q G = 0) → ∀ q ∈ X.add_102 y f,
      eval q G = 0 := by
  intro p hp hG q hq
  obtain ⟨s, x, hc, hx, rfl⟩ := integral_scaling_avoid_primes hp
  obtain ⟨z, hz, rfl⟩ := exists_galois_period_transform hq s
  have hd := X.differential_identity hx
  have hA : AnalyticOnNhd ℂ (fun x => eval (exists_chart_for_parameter_fiber X y f s x) G) (Set.univ ×ˢ X.domain) :=
    fun x hx =>
    (AnalyticOnNhd.eval_mvPolynomial G _ (Set.mem_univ _)).comp (analytic_at_fiber_chart ana_103 s hx.2)
  exact hA.eqOn_zero_of_preconnected_of_eventuallyEq_zero
    (isPreconnected_univ.prod X.isPreconnected)
    (z₀ := x) ⟨Set.mem_univ _, hd⟩ ((tendsto_nhdsWithin_iff.2
      ⟨(analytic_at_fiber_chart ana_103 s hd).continuousAt, eventually_chart_mem_cone hc hd⟩).eventually hG)
        ⟨Set.mem_univ _, hz⟩

end ArithmeticAnalysis.System
