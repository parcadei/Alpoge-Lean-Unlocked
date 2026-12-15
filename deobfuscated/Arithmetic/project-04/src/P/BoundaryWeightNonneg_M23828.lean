import P.ExistsValuationAdaptedCoordinates_M66415

noncomputable section

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal

namespace w_arith.PolynomialLinearAlgebra_1.Core
open Hyperbolic_1 (Space_1 exists_bounded_radical_certificate)

private theorem boundary_weight_nonneg {n : ℕ} {X : Type} (U : BoundaryClosedFlags X n) (x : X) : 0 ≤ U.α x := by
  unfold BoundaryClosedFlags.α
  apply Real.log_nonneg
  have : 0 ≤ exists_bounded_radical_certificate (U.p x) := Finset.sum_nonneg fun i _ => sq_nonneg _
  linarith

private theorem sublevel_mono_on_domain {n : ℕ} {X : Type} [TopologicalSpace X] (U : BoundaryClosedFlags X n) {ψ₁ ψ₂ : X → ℝ}
    (h : ∀ x ∈ U.Ω, ψ₁ x ≤ ψ₂ x) : U.exists_spanning_families_of_power_bound ψ₁ ⊆ U.exists_spanning_families_of_power_bound ψ₂ := by
  intro f hf
  obtain ⟨hf, hz, hm⟩ := hf
  refine ⟨hf, hz, lt_of_le_of_lt ?_ hm⟩
  unfold BoundaryClosedFlags.paired_integrals_eq_diagonal
  refine lintegral_mono fun ξ => ENNReal.tsum_le_tsum fun x => ?_
  simp only []
  gcongr
  exact h x.1 x.2.1

private theorem derivation_valuation_mono {n : ℕ} {X : Type} [TopologicalSpace X] (U : BoundaryClosedFlags X n) {ψ₁ ψ₂ : X → ℝ}
    (h : ∀ x ∈ U.Ω, ψ₁ x ≤ ψ₂ x) : U.derivation_coordinate_valuation ψ₁ ⊆ U.derivation_coordinate_valuation ψ₂ := by
  rintro f ⟨hf, hz, C, hC⟩
  refine ⟨hf, hz, max C 0, fun x hx => ?_⟩
  calc ‖f x‖ ^ 2 ≤ C * Real.exp (ψ₁ x) := hC x hx
    _ ≤ max C 0 * Real.exp (ψ₁ x) := mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le
    _ ≤ max C 0 * Real.exp (ψ₂ x) :=
      mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (h x hx)) (le_max_right _ _)

private theorem cusp_dimension_estimate {n : ℕ} {X : Type} [TopologicalSpace X] (U : BoundaryClosedFlags X (n + 1)) (hl : EquivariantRadialContraction)
    (hU : U.radial_contraction_condition) (φ : X → ℝ) (hφ : U.IsMeromorphicUnitAtCusp φ) (c : ℝ) (k b : ℕ) (hk : 0 < k)
    (hdim : ∀ m : ℕ, 0 < m → c * ((m * k : ℕ) : ℝ) ^ (n + 1) ≤
      (n + 1).factorial * dim (U.derivation_coordinate_valuation (((m * k : ℕ) : ℝ) • φ + (b : ℝ) • U.α))) :
    c ≤ U.compact_chart_density_gluing φ := by
  obtain ⟨-, -, -, -, -, -, hα, -, -⟩ := hl.germ_control_of_bounded_norm (n + 1) X U hU
  have hfd := (hl.module_condition (n + 1) X U hU).2
  have h_loc_9733 : U.IsMeromorphicUnitAtCusp U.α := Submodule.subset_span hα
  have : Nonempty (Ioi (0 : ℝ)) := ⟨⟨1, Set.mem_Ioi.2 one_pos⟩⟩
  unfold BoundaryClosedFlags.compact_chart_density_gluing
  refine le_ciInf fun ε => ?_
  have hε : (0 : ℝ) < ε := ε.2
  have hψ : U.IsMeromorphicUnitAtCusp (φ + (ε : ℝ) • U.α) := Submodule.add_mem _ hφ (Submodule.smul_mem _ _ h_loc_9733)
  obtain ⟨-, -, -, -, C, hC⟩ := hfd _ hψ
  apply Filter.le_limsup_of_frequently_le
  · rw [Filter.frequently_atTop]
    intro a
    set m : ℕ := ⌈max a ((b + n + 2) / (ε : ℝ))⌉₊ + 1 with h_arg_5314
    have hm0 : 0 < m := by omega
    have hmax : max a ((b + n + 2) / (ε : ℝ)) ≤ m := by
      rw [h_arg_5314]; push_cast
      linarith [Nat.le_ceil (max a ((b + n + 2) / (ε : ℝ)))]
    set s : ℝ := ((m * k : ℕ) : ℝ) with h_arg_579
    have hms : (m : ℝ) ≤ s := by
      rw [h_arg_579]; push_cast
      have : (1 : ℝ) ≤ k := by exact_mod_cast hk
      nlinarith [(Nat.cast_nonneg m : (0 : ℝ) ≤ m)]
    have hs0 : 0 < s := lt_of_lt_of_le (by exact_mod_cast hm0) hms
    have h_lt_263 : (b + n + 2 : ℝ) ≤ s * ε := by
      have h1 : (b + n + 2) / (ε : ℝ) ≤ s := le_trans (le_trans (le_max_right _ _) hmax) hms
      rwa [div_le_iff₀ hε] at h1
    refine ⟨s, le_trans (le_trans (le_max_left _ _) hmax) hms, ?_⟩
    have h_ne_zero_999 : U.IsMeromorphicUnitAtCusp (s • φ + (b : ℝ) • U.α) :=
      Submodule.add_mem _ (Submodule.smul_mem _ _ hφ) (Submodule.smul_mem _ _ h_loc_9733)
    have hsub := (hfd _ h_ne_zero_999).2.2.2.1
    have hincl : U.derivation_coordinate_valuation (s • φ + (b : ℝ) • U.α) ⊆ U.exists_spanning_families_of_power_bound (s • (φ + (ε : ℝ) • U.α)) := by
      refine hsub.trans (sublevel_mono_on_domain U fun x _ => ?_)
      have := boundary_weight_nonneg U x
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      push_cast
      nlinarith
    have hfin := (hfd _ (Submodule.smul_mem _ s hψ)).1
    have h_le_4336 : dim (U.derivation_coordinate_valuation (s • φ + (b : ℝ) • U.α)) ≤ dim (U.exists_spanning_families_of_power_bound (s • (φ + (ε : ℝ) • U.α))) :=
      Submodule.finrank_mono (Submodule.span_mono hincl)
    have h1 := hdim m hm0
    rw [le_div_iff₀ (pow_pos hs0 _)]
    calc c * s ^ (n + 1) ≤ (n + 1).factorial * dim (U.derivation_coordinate_valuation (s • φ + (b : ℝ) • U.α)) := h1
      _ ≤ _ := by
        gcongr
  · refine Filter.isBoundedUnder_of_eventually_le (a := (n + 1).factorial * C) ?_
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with s hs
    have hs0 : 0 < s ^ (n + 1) := pow_pos (by linarith) _
    rw [div_le_iff₀ hs0]
    have := hC s hs
    have hf : (0 : ℝ) ≤ (n + 1).factorial := by positivity
    calc ((n + 1).factorial : ℝ) * dim (U.exists_spanning_families_of_power_bound (s • (φ + (ε : ℝ) • U.α)))
        ≤ (n + 1).factorial * (C * s ^ (n + 1)) := mul_le_mul_of_nonneg_left this hf
      _ = _ := by ring

private theorem independent_function_family_bound {n : ℕ} {X : Type} [TopologicalSpace X] (U : BoundaryClosedFlags X n) (hl : EquivariantRadialContraction) (hU : U.radial_contraction_condition)
    {ψ : X → ℝ} (hψ : U.IsMeromorphicUnitAtCusp ψ) {κ : Type} [Fintype κ] (F : κ → X → ℂ) (hF : LinearIndependent ℂ F)
    (hmem : ∀ x, F x ∈ U.derivation_coordinate_valuation ψ) : Fintype.card κ ≤ dim (U.derivation_coordinate_valuation ψ) := by
  have := ((hl.module_condition n X U hU).2 ψ hψ).2.1
  let G : κ → Submodule.span ℂ (U.derivation_coordinate_valuation ψ) := fun x => ⟨F x, Submodule.subset_span (hmem x)⟩
  have hG : LinearIndependent ℂ G := LinearIndependent.of_comp (Submodule.span ℂ (U.derivation_coordinate_valuation ψ)).subtype hF
  exact hG.fintype_card_le_finrank

private theorem mul_mem_of_exponential_bound {n : ℕ} {X : Type} [TopologicalSpace X] (U : BoundaryClosedFlags X n) {f g : X → ℂ} {φ ψ : X → ℝ}
    (hf : f ∈ U.derivation_coordinate_valuation φ) (hg : U.DifferentiablePointGerm g) (hgb : ∃ C : ℝ, ∀ y ∈ U.Ω, ‖g y‖ ^ 2 ≤ C * Real.exp (ψ y)) :
    (fun y => f y * g y) ∈ U.derivation_coordinate_valuation (φ + ψ) := by
  obtain ⟨hfh, eq_zero_of_rat_mul_integral, C₁, hC₁⟩ := hf
  obtain ⟨C₂, hC₂⟩ := hgb
  refine ⟨fun O τ hτ => (hfh O τ hτ).mul (hg O τ hτ), fun y hy => by simp [eq_zero_of_rat_mul_integral y hy], C₁ * C₂, fun y hy => ?_⟩
  have h1 := hC₁ y hy
  have h2 := hC₂ y hy
  rw [norm_mul, mul_pow, Pi.add_apply, Real.exp_add]
  calc ‖f y‖ ^ 2 * ‖g y‖ ^ 2 ≤ (C₁ * Real.exp (φ y)) * (C₂ * Real.exp (ψ y)) :=
        mul_le_mul h1 h2 (by positivity) (le_trans (by positivity) h1)
    _ = C₁ * C₂ * (Real.exp (φ y) * Real.exp (ψ y)) := by ring

private theorem pow_mem_derivation_coordinate_valuation_smul {n : ℕ} {X : Type} [TopologicalSpace X] (U : BoundaryClosedFlags X n) {f : X → ℂ} {φ : X → ℝ}
    (hf : f ∈ U.derivation_coordinate_valuation φ) (p : ℕ) (hp : 0 < p) : (fun y => f y ^ p) ∈ U.derivation_coordinate_valuation ((p : ℝ) • φ) := by
  obtain ⟨hfh, eq_zero_of_rat_mul_integral, C, hC⟩ := hf
  refine ⟨fun O τ hτ => (hfh O τ hτ).pow p, fun y hy => by simp [eq_zero_of_rat_mul_integral y hy, hp.ne'], C ^ p, fun y hy => ?_⟩
  rw [norm_pow, ← pow_mul, pow_mul', Pi.smul_apply, smul_eq_mul, Real.exp_nat_mul, ← mul_pow]
  exact pow_le_pow_left₀ (by positivity) (hC y hy) _

private theorem regular_at_point_mul_of_bounded {n : ℕ} {X : Type} [TopologicalSpace X] (U : BoundaryClosedFlags X n) {f g : X → ℂ} {x : X} {N : ℕ}
    (hf : U.regular_at_point f x N) (B : ℝ) (hg : ∀ᶠ z in 𝓝[U.Ω] x, ‖g z‖ ≤ B) :
    U.regular_at_point (fun z => f z * g z) x N := by
  obtain ⟨C, hC⟩ := hf
  refine ⟨C * max B 0, ?_⟩
  filter_upwards [hC, hg] with z h1 h2
  rw [norm_mul]
  have h3 : ‖g z‖ ≤ max B 0 := h2.trans (le_max_left _ _)
  calc ‖f z‖ * ‖g z‖ ≤ (C * ‖U.p z - U.p x‖ ^ N) * max B 0 :=
        mul_le_mul h1 h3 (norm_nonneg _) ((norm_nonneg _).trans h1)
    _ = C * max B 0 * ‖U.p z - U.p x‖ ^ N := by ring

private theorem regular_at_point_finset_sum {n : ℕ} {X : Type} [TopologicalSpace X] (U : BoundaryClosedFlags X n) {κ : Type} (t : Finset κ)
    (f : κ → X → ℂ) {x : X} {N : ℕ} (hf : ∀ i ∈ t, U.regular_at_point (f i) x N) :
    U.regular_at_point (fun z => ∑ i ∈ t, f i z) x N := by
  classical
  induction t using Finset.induction_on with
  | empty => exact ⟨0, Filter.Eventually.of_forall fun z => by simp⟩
  | insert a t ha ih =>
    obtain ⟨C, hC⟩ := hf a (Finset.mem_insert_self a t)
    obtain ⟨D, hD⟩ := ih fun i hi => hf i (Finset.mem_insert_of_mem hi)
    refine ⟨C + D, ?_⟩
    filter_upwards [hC, hD] with z h1 h2
    rw [Finset.sum_insert ha]
    calc ‖f a z + ∑ i ∈ t, f i z‖ ≤ ‖f a z‖ + ‖∑ i ∈ t, f i z‖ := norm_add_le _ _
      _ ≤ C * ‖U.p z - U.p x‖ ^ N + D * ‖U.p z - U.p x‖ ^ N := add_le_add h1 h2
      _ = (C + D) * ‖U.p z - U.p x‖ ^ N := by ring

private theorem regular_at_point_pow {n : ℕ} {X : Type} [TopologicalSpace X] (U : BoundaryClosedFlags X n) {f : X → ℂ} {x : X} {a : ℕ}
    (hf : U.regular_at_point f x a) (p : ℕ) : U.regular_at_point (fun z => f z ^ p) x (p * a) := by
  obtain ⟨C, hC⟩ := hf
  refine ⟨C ^ p, ?_⟩
  filter_upwards [hC] with z h
  rw [norm_pow, pow_mul', ← mul_pow]
  exact pow_le_pow_left₀ (norm_nonneg _) h p

private theorem regular_at_point_of_nonzero_factor {n : ℕ} {X : Type} [TopologicalSpace X] (U : BoundaryClosedFlags X n) {s h : X → ℂ} {x : X}
    {N : ℕ} (wed_100 : U.regular_at_point (fun z => s z * h z) x N) (hs : ContinuousWithinAt s U.Ω x) (hs0 : s x ≠ 0) :
    U.regular_at_point h x N := by
  obtain ⟨C, hC⟩ := wed_100
  have hpos : 0 < ‖s x‖ := norm_pos_iff.2 hs0
  have h_loc_19040 : ∀ᶠ z in 𝓝[U.Ω] x, ‖s x‖ / 2 < ‖s z‖ := hs.norm.eventually (lt_mem_nhds (half_lt_self hpos))
  refine ⟨C * (2 / ‖s x‖), ?_⟩
  filter_upwards [hC, h_loc_19040] with z h1 h2
  rw [norm_mul] at h1
  have h4 : ‖h z‖ * (‖s x‖ / 2) ≤ C * ‖U.p z - U.p x‖ ^ N :=
    le_trans (mul_le_mul_of_nonneg_left h2.le (norm_nonneg _)) (by rw [mul_comm]; exact h1)
  calc ‖h z‖ = ‖h z‖ * (‖s x‖ / 2) * (2 / ‖s x‖) := by field_simp
    _ ≤ C * ‖U.p z - U.p x‖ ^ N * (2 / ‖s x‖) := mul_le_mul_of_nonneg_right h4 (by positivity)
    _ = C * (2 / ‖s x‖) * ‖U.p z - U.p x‖ ^ N := by ring

private theorem regular_family_of_continuous_denominators {n : ℕ} {X : Type} [TopologicalSpace X] (U : BoundaryClosedFlags X n) {r : ℕ}
    {ι : Fin r → Type} [∀ j, Fintype (ι j)] (N : ℕ) (x : Fin r → X) (hx : ∀ j, x j ∈ U.Ω)
    (s : Fin r → X → ℂ) (hs : ∀ j, ContinuousOn (s j) U.Ω) (hs0 : ∀ j, s j (x j) ≠ 0)
    (intermediate_field_valuation_condition_holds_3 : ∀ i j, i < j → U.regular_at_point (s j) (x i) N) (F : ∀ j, ι j → X → ℂ)
    (hF : ∀ j a, ContinuousOn (F j a) U.Ω)
    (hind : ∀ j (g : ι j → ℂ), U.regular_at_point (∑ a, g a • F j a) (x j) N → g = 0) :
    LinearIndependent ℂ (fun y : (Σ j, ι j) => fun z => s y.1 z * F y.1 y.2 z) := by
  classical
  rw [Fintype.linearIndependent_iff]
  intro g hg
  have hg' : ∀ z, ∑ y, g y * (s y.1 z * F y.1 y.2 z) = 0 := by
    intro z
    have := congrFun hg z
    simpa [Finset.sum_apply] using this
  suffices h : ∀ j : Fin r, ∀ a, g ⟨j, a⟩ = 0 by
    intro y; exact h y.1 y.2
  intro j
  induction j using WellFoundedLT.induction with
  | _ j ih =>
  have hsplit : ∀ z, s j z * ∑ a, g ⟨j, a⟩ * F j a z =
      -∑ y, if j < y.1 then g y * (s y.1 z * F y.1 y.2 z) else 0 := by
    intro z
    rw [eq_neg_iff_add_eq_zero]
    have e1 : s j z * ∑ a, g ⟨j, a⟩ * F j a z =
        ∑ y, if y.1 = j then g y * (s y.1 z * F y.1 y.2 z) else 0 := by
      rw [Fintype.sum_sigma, Finset.sum_eq_single j]
      · rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun a _ => ?_
        split_ifs with h
        · ring
        · exact absurd rfl h
      · intro b _ hb; simp [hb]
      · intro h; exact absurd (Finset.mem_univ j) h
    rw [e1, ← Finset.sum_add_distrib]
    refine Eq.trans (Finset.sum_congr rfl fun y _ => ?_) (hg' z)
    rcases lt_trichotomy y.1 j with h | h | h
    · have : g y = 0 := ih y.1 h y.2
      simp [this]
    · simp [h]
    · simp [h, h.ne']
  have hH : U.regular_at_point (fun z => ∑ y ∈ Finset.univ,
      (fun y z => if j < y.1 then g y * (s y.1 z * F y.1 y.2 z) else 0) y z) (x j) N := by
    refine regular_at_point_finset_sum U Finset.univ _ fun y _ => ?_
    by_cases h : j < y.1
    · simp only [h, ↓reduceIte]
      have hc := ((hF y.1 y.2) (x j) (hx j)).norm
      have h1 := regular_at_point_mul_of_bounded U (intermediate_field_valuation_condition_holds_3 j y.1 h) (‖g y‖ * (‖F y.1 y.2 (x j)‖ + 1))
        (g := fun z => g y * F y.1 y.2 z) (by
          filter_upwards [hc.eventually (gt_mem_nhds (lt_add_one _))] with z hz
          rw [norm_mul]
          exact mul_le_mul_of_nonneg_left hz.le (norm_nonneg _))
      refine (congrArg (fun f => U.regular_at_point f (x j) N) ?_).mp h1
      funext z; ring
    · simp only [h, ↓reduceIte]
      exact ⟨0, Filter.Eventually.of_forall fun z => by simp⟩
  have hG : U.regular_at_point (fun z => s j z * (∑ a, g ⟨j, a⟩ • F j a) z) (x j) N := by
    obtain ⟨C, hC⟩ := hH
    refine ⟨C, ?_⟩
    filter_upwards [hC] with z hz
    have e : s j z * (∑ a, g ⟨j, a⟩ • F j a) z =
        -∑ y, if j < y.1 then g y * (s y.1 z * F y.1 y.2 z) else 0 := by
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
      exact hsplit z
    rw [e, norm_neg]
    exact hz
  have := hind j (fun a => g ⟨j, a⟩) (regular_at_point_of_nonzero_factor U hG ((hs j) (x j) (hx j)) (hs0 j))
  intro a
  exact congrFun this a

theorem local_continuity_condition_holds : continuous_map_of_differentiable_chart := by
  intro hl _ n c μ t r X _ U Λ x hU hΛ ht hx
  classical
  have hS : U.radial_contraction_condition := hU.1
  have hαt : U.IsMeromorphicUnitAtCusp U.α := Submodule.subset_span (hl.germ_control_of_bounded_norm (n + 1) X U hS).2.2.2.2.2.2.1
  have hcont : ∀ f, U.DifferentiablePointGerm f → ContinuousOn f U.Ω := (hl.analytic_family_specialization_1 (n + 1) X U hS).2.2.2.2.2.1
  simp only [BoundaryClosedFlags.NormalizedMomentBounds] at hx
  have h_mem_1366 : ∀ i, x i ∈ U.Ω := fun i => (hx i).1
  choose c' F h_loc_16142 h_arg_1169 using fun i => (hx i).2.1
  choose k hk σ h_arg_8189 h_ne_zero_434 h_loc_8803 using fun i => (hx i).2.2
  obtain ⟨K₀, hK₀⟩ : ∃ K₀, K₀ = ∏ i, k i := ⟨∏ i, k i, rfl⟩
  have h_lt_245 : 0 < K₀ := hK₀ ▸ Finset.prod_pos fun i _ => hk i
  have hdvd : ∀ i, ∃ e, k i * e = K₀ := fun i =>
    by
    obtain ⟨e, h⟩ := Finset.dvd_prod_of_mem k (Finset.mem_univ i)
    exact ⟨e, by rw [hK₀, h]⟩
  choose e he using hdvd
  have h_lt_18 : ∀ i, 0 < e i := fun i => by
    rcases Nat.eq_zero_or_pos (e i) with h | h
    · have := he i; rw [h, mul_zero] at this; omega
    · exact h
  set b : ℕ := ∑ i, c' i with hb
  have hcb : ∀ i, (c' i : ℝ) ≤ b := fun i => by
    exact_mod_cast Finset.single_le_sum (fun j _ => Nat.zero_le (c' j)) (Finset.mem_univ i)
  have h_le_6537 : (t : ℝ) ≠ 0 := by exact_mod_cast ht.ne'
  have hφ : U.IsMeromorphicUnitAtCusp (Λ + ((c : ℝ) / t) • U.α) := Submodule.add_mem _ hΛ (Submodule.smul_mem _ _ hαt)
  refine cusp_dimension_estimate U hl hS _ hφ _ (t * K₀) b (Nat.mul_pos ht h_lt_245) fun m hm => ?_
  set M : ℕ := m * (t * K₀) with hM
  set l : ℕ := m * K₀ with hl'
  have hψ : U.IsMeromorphicUnitAtCusp ((M : ℝ) • (Λ + ((c : ℝ) / t) • U.α) + (b : ℝ) • U.α) :=
    Submodule.add_mem _ (Submodule.smul_mem _ _ hφ) (Submodule.smul_mem _ _ hαt)
  have hG := regular_family_of_continuous_denominators U (ι := fun _ => Fin ((l * (t * μ) + n).choose (n + 1)))
    (l * (t * μ)) x h_mem_1366 (fun i z => σ i z ^ (m * t * e i))
    (fun i => (hcont _ (h_arg_8189 i).1).pow _) (fun i => pow_ne_zero _ (h_ne_zero_434 i))
    (fun i j hij => by
      have h1 := regular_at_point_pow U (h_loc_8803 j i hij) (m * t * e j)
      have h2 : m * t * e j * (k j * μ) = l * (t * μ) := by rw [hl', ← he j]; ring
      rwa [h2] at h1)
    (fun i => F i l) (fun i a => hcont _ (h_loc_16142 i l a).1) (fun i => h_arg_1169 i l)
  have hmem : ∀ y : (Σ _ : Fin r, Fin ((l * (t * μ) + n).choose (n + 1))),
      (fun z => σ y.1 z ^ (m * t * e y.1) * F y.1 l y.2 z) ∈
        U.derivation_coordinate_valuation ((M : ℝ) • (Λ + ((c : ℝ) / t) • U.α) + (b : ℝ) • U.α) := by
    rintro ⟨i, a⟩
    have h1 := pow_mem_derivation_coordinate_valuation_smul U (h_arg_8189 i) (m * t * e i) (Nat.mul_pos (Nat.mul_pos hm ht) (h_lt_18 i))
    obtain ⟨h_loc_577, -, C, hC⟩ := h_loc_16142 i l a
    have h2 := mul_mem_of_exponential_bound U h1 h_loc_577 ⟨C, hC⟩
    refine derivation_valuation_mono U (fun z _ => ?_) h2
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    have h3 : ((m * t * e i : ℕ) : ℝ) * ((k i : ℝ) * Λ z) = (M : ℝ) * Λ z := by
      rw [← mul_assoc]; congr 1; rw [hM, ← he i]; push_cast; ring
    have h4 : ((l * c + c' i : ℕ) : ℝ) = (M : ℝ) * ((c : ℝ) / t) + c' i := by
      rw [hM, hl']; push_cast; field_simp
    rw [h3, h4]
    have := mul_le_mul_of_nonneg_right (hcb i) (boundary_weight_nonneg U z)
    nlinarith
  have hcard := independent_function_family_bound U hl hS hψ _ hG hmem
  have h_mem_1759 : (l * (t * μ)) ^ (n + 1) ≤ (n + 1).factorial * (l * (t * μ) + n).choose (n + 1) := by
    have h := Nat.pow_sub_le_descFactorial (l * (t * μ) + n) (n + 1)
    rwa [Nat.descFactorial_eq_factorial_mul_choose, show l * (t * μ) + n + 1 - (n + 1) = l * (t * μ) by omega] at h
  have key : r * μ ^ (n + 1) * M ^ (n + 1) ≤
      (n + 1).factorial * dim (U.derivation_coordinate_valuation ((M : ℝ) • (Λ + ((c : ℝ) / t) • U.α) + (b : ℝ) • U.α)) := by
    calc r * μ ^ (n + 1) * M ^ (n + 1) = r * (l * (t * μ)) ^ (n + 1) := by rw [hM, hl']; ring
      _ ≤ r * ((n + 1).factorial * (l * (t * μ) + n).choose (n + 1)) := Nat.mul_le_mul_left _ h_mem_1759
      _ = (n + 1).factorial * Fintype.card (Σ _ : Fin r, Fin ((l * (t * μ) + n).choose (n + 1))) := by
        simp [Fintype.card_sigma]; ring
      _ ≤ _ := Nat.mul_le_mul_left _ hcard
  exact_mod_cast key

end w_arith.PolynomialLinearAlgebra_1.Core
