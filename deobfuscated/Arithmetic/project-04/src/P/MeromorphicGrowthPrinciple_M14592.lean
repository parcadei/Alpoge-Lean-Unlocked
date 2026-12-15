import P.ModelLiftingPrinciples_M51216
import P.DifferentiablePullbackOfCoordinates_M33489

noncomputable section

open Set Filter Topology

namespace w_arith.PolynomialLinearAlgebra_1.FiltrationBreakpoints
open Hyperbolic_1 (Space_1 exists_bounded_radical_certificate)

private def meromorphic_growth_condition_3 (h : ℂ → ℝ) : Prop :=
  ∃ (N : ℕ) (C : ℝ), 0 ≤ C ∧ ∀ᶠ s in 𝓝[≠] (0 : ℂ), ‖s‖ ^ N * h s ≤ C

private lemma eventually_norm_le_one_nhds_ne_zero : ∀ᶠ s in 𝓝[≠] (0 : ℂ), ‖s‖ ≤ 1 := by
  refine nhdsWithin_le_nhds ?_
  filter_upwards [Metric.closedBall_mem_nhds (0 : ℂ) zero_lt_one] with s hs
  simpa using hs

private lemma meromorphic_growth_condition_3.mono {h h' : ℂ → ℝ} (hb : meromorphic_growth_condition_3 h) (hle : ∀ᶠ s in 𝓝[≠] (0 : ℂ), h' s ≤ h s) :
    meromorphic_growth_condition_3 h' := by
  obtain ⟨N, C, hC, hb⟩ := hb
  refine ⟨N, C, hC, ?_⟩
  filter_upwards [hb, hle] with s hs hs'
  exact (mul_le_mul_of_nonneg_left hs' (pow_nonneg (norm_nonneg s) N)).trans hs

private lemma meromorphic_growth_condition_3.const {c : ℝ} (hc : 0 ≤ c) : meromorphic_growth_condition_3 fun _ => c :=
  ⟨0, c, hc, Eventually.of_forall fun s => by simp⟩

private lemma meromorphic_growth_condition_3.exists_uniform_power_bound {h : ℂ → ℝ} (hb : meromorphic_growth_condition_3 h) :
    ∃ N : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ M, N ≤ M → ∀ᶠ s in 𝓝[≠] (0 : ℂ), ‖s‖ ^ M * h s ≤ C := by
  obtain ⟨N, C, hC, hb⟩ := hb
  refine ⟨N, C, hC, fun M hM => ?_⟩
  filter_upwards [hb, eventually_norm_le_one_nhds_ne_zero] with s hs h1
  have exc_101 : 0 ≤ ‖s‖ ^ (M - N) := pow_nonneg (norm_nonneg s) _
  have mem_base_of_mem_dvr_localizations : ‖s‖ ^ (M - N) ≤ 1 := pow_le_one₀ (norm_nonneg s) h1
  have he : ‖s‖ ^ M * h s = ‖s‖ ^ (M - N) * (‖s‖ ^ N * h s) := by
    rw [← mul_assoc, ← pow_add, Nat.sub_add_cancel hM]
  rw [he]
  nlinarith [mul_nonneg exc_101 (sub_nonneg.2 hs), mul_nonneg (sub_nonneg.2 mem_base_of_mem_dvr_localizations) hC]

private lemma meromorphic_growth_condition_3.add {h h' : ℂ → ℝ} (hb : meromorphic_growth_condition_3 h) (hb' : meromorphic_growth_condition_3 h') :
    meromorphic_growth_condition_3 (h + h') := by
  obtain ⟨N, C, hC, hN⟩ := hb.exists_uniform_power_bound
  obtain ⟨N', C', hC', hN'⟩ := hb'.exists_uniform_power_bound
  refine ⟨N + N', C + C', add_nonneg hC hC', ?_⟩
  filter_upwards [hN _ (Nat.le_add_right N N'), hN' _ (Nat.le_add_left N' N)] with s hs hs'
  simp only [Pi.add_apply, mul_add]
  linarith

private lemma meromorphic_growth_condition_3.pol_100 {ι : Type} (t : Finset ι) (h : ι → ℂ → ℝ) (hb : ∀ i ∈ t, meromorphic_growth_condition_3 (h i)) :
    meromorphic_growth_condition_3 fun s => ∑ i ∈ t, h i s := by
  classical
  induction t using Finset.induction_on with
  | empty => exact meromorphic_growth_condition_3.mono (meromorphic_growth_condition_3.const le_rfl) (Eventually.of_forall fun s => by simp)
  | insert i t hi ih =>
    refine meromorphic_growth_condition_3.mono ((hb i (Finset.mem_insert_self i t)).add
      (ih fun j hj => hb j (Finset.mem_insert_of_mem hj))) (Eventually.of_forall fun s => le_of_eq ?_)
    rw [Finset.sum_insert hi]
    rfl

private lemma meromorphic_growth_condition_3.mul {h h' : ℂ → ℝ} (hb : meromorphic_growth_condition_3 h) (hb' : meromorphic_growth_condition_3 h') (h0 : ∀ s, 0 ≤ h' s) :
    meromorphic_growth_condition_3 (h * h') := by
  obtain ⟨N, C, hC, hN⟩ := hb
  obtain ⟨N', C', hC', hN'⟩ := hb'
  refine ⟨N + N', C * C', mul_nonneg hC hC', ?_⟩
  filter_upwards [hN, hN'] with s hs hs'
  have he : ‖s‖ ^ (N + N') * (h * h') s = (‖s‖ ^ N * h s) * (‖s‖ ^ N' * h' s) := by
    simp only [Pi.mul_apply, pow_add]
    ring
  rw [he]
  exact mul_le_mul hs hs' (mul_nonneg (pow_nonneg (norm_nonneg s) _) (h0 s)) hC

private lemma meromorphic_growth_condition_3.pow {h : ℂ → ℝ} (hb : meromorphic_growth_condition_3 h) (h0 : ∀ s, 0 ≤ h s) (k : ℕ) :
    meromorphic_growth_condition_3 fun s => h s ^ k := by
  induction k with
  | zero => exact meromorphic_growth_condition_3.mono (meromorphic_growth_condition_3.const zero_le_one) (Eventually.of_forall fun s => by simp)
  | succ k ih =>
    exact meromorphic_growth_condition_3.mono (ih.mul hb h0) (Eventually.of_forall fun s => le_of_eq (pow_succ _ _))

private lemma meromorphic_growth_condition_3.norm_growth_of_meromorphic_at {g : ℂ → ℂ} (hg : MeromorphicAt g 0) : meromorphic_growth_condition_3 fun s => ‖g s‖ := by
  obtain ⟨N, hN⟩ := hg
  refine ⟨N, ‖(0 - 0 : ℂ) ^ N • g 0‖ + 1, by positivity, nhdsWithin_le_nhds ?_⟩
  filter_upwards [hN.continuousAt.norm.eventually (gt_mem_nhds (lt_add_one _))] with s hs
  simpa [norm_smul, norm_pow] using hs.le

private lemma meromorphic_at_zero_of_growth {h : ℂ → ℂ} (hd : ∀ᶠ s in 𝓝[≠] (0 : ℂ), DifferentiableAt ℂ h s)
    (hb : meromorphic_growth_condition_3 fun s => ‖h s‖) : MeromorphicAt h 0 := by
  obtain ⟨N, C, hC, hb⟩ := hb
  refine ⟨N + 1, ?_⟩
  set S : Set ℂ := {z | z ∈ ({0}ᶜ : Set ℂ) → DifferentiableAt ℂ h z}
  have hS : S ∈ 𝓝 (0 : ℂ) := eventually_nhdsWithin_iff.1 hd
  have hdiff : DifferentiableOn ℂ (fun z => (z - 0) ^ (N + 1) • h z) (S \ {0}) := fun z hz =>
    (((differentiableAt_id.sub_const 0).pow _).smul (hz.1 hz.2)).differentiableWithinAt
  have hcont : ContinuousAt (fun z : ℂ => (z - 0) ^ (N + 1) • h z) 0 := by
    refine continuousWithinAt_compl_self.1 ?_
    show Tendsto _ _ _
    have h0 : (fun z : ℂ => (z - 0) ^ (N + 1) • h z) 0 = 0 := by simp
    rw [h0]
    refine squeeze_zero_norm' ?_ (?_ : Tendsto (fun z : ℂ => ‖z‖ * C) (𝓝[≠] 0) (𝓝 0))
    · filter_upwards [hb] with z hz
      rw [sub_zero, norm_smul, norm_pow, pow_succ, mul_comm (‖z‖ ^ N) ‖z‖, mul_assoc]
      exact mul_le_mul_of_nonneg_left hz (norm_nonneg z)
    · have : Tendsto (fun z : ℂ => ‖z‖ * C) (𝓝 0) (𝓝 (‖(0 : ℂ)‖ * C)) :=
        (continuous_norm.tendsto 0).mul_const C
      simpa using this.mono_left nhdsWithin_le_nhds
  exact ((Complex.differentiableOn_compl_singleton_and_continuousAt_iff hS).1 ⟨hdiff, hcont⟩).analyticAt hS

variable {X : Type} [TopologicalSpace X] {n : ℕ}

private lemma eventually_continuous_orbit_in_chart {U : BoundaryClosedFlags X n} {σ : ℂ → X} (hσ : U.matrix_orbit_condition σ) :
    ∀ᶠ s in 𝓝[≠] (0 : ℂ), ContinuousAt σ s ∧ σ s ∈ U.Ω ∧ ∀ᶠ t in 𝓝 s, σ t ∈ U.Ω := by
  have h2 := eventually_eventually_nhdsWithin.2 hσ.1
  filter_upwards [hσ.1, h2, self_mem_nhdsWithin] with s hs hs' hs0
  refine ⟨hs.1, hs.2, ?_⟩
  rw [nhdsWithin_eq_nhds.2 (isOpen_compl_singleton.mem_nhds hs0)] at hs'
  exact hs'.mono fun t ht => ht.2

private lemma meromorphic_polynomial_along_orbit {U : BoundaryClosedFlags X n} {σ : ℂ → X} (hσ : U.matrix_orbit_condition σ) (Q : MvPolynomial (Fin n) ℂ) :
    MeromorphicAt (fun s => MvPolynomial.eval (U.p (σ s)) Q) 0 := by
  induction Q using MvPolynomial.induction_on with
  | C c =>
    have e : (fun s => MvPolynomial.eval (U.p (σ s)) (MvPolynomial.C c)) = fun _ => c := by
      funext s
      simp
    rw [e]
    exact MeromorphicAt.const c 0
  | add p q hp hq =>
    have e : (fun s => MvPolynomial.eval (U.p (σ s)) (p + q)) =
        (fun s => MvPolynomial.eval (U.p (σ s)) p) + fun s => MvPolynomial.eval (U.p (σ s)) q := by
      funext s
      simp
    rw [e]
    exact hp.add hq
  | mul_X p i hp =>
    have e : (fun s => MvPolynomial.eval (U.p (σ s)) (p * MvPolynomial.X i)) =
        (fun s => MvPolynomial.eval (U.p (σ s)) p) * fun s => U.p (σ s) i := by
      funext s
      simp
    rw [e]
    exact hp.mul (hσ.2 i)

private lemma differentiable_chart_composition {U : BoundaryClosedFlags X n} (hS : extend_family_off_zero_locus) (hU : U.radial_contraction_condition) {f : X → ℂ}
    (hf : U.DifferentiablePointGerm f) {σ : ℂ → X} {s : ℂ} (hc : ContinuousAt σ s) (hx : σ s ∈ U.Ω) (exi_115 : ∀ᶠ t in 𝓝 s, σ t ∈ U.Ω)
    (hp : DifferentiableAt ℂ (fun t => U.p (σ t)) s) : DifferentiableAt ℂ (f ∘ σ) s := by
  have SL := hS n X U hU
  obtain ⟨O, τ, hτ, h_loc_4461, h_le_367, hd⟩ := (SL.2.2.2.2.1 f).1 hf (σ s) hx
  have hloc := SL.2.2.2.1 O τ hτ (U.p (σ s)) h_loc_4461
  rw [h_le_367] at hloc
  have htend : Tendsto σ (𝓝 s) (𝓝[U.Ω] (σ s)) := tendsto_nhdsWithin_iff.2 ⟨hc, exi_115⟩
  have hcomp : DifferentiableAt ℂ ((f ∘ τ) ∘ fun t => U.p (σ t)) s :=
    (hd.differentiableAt (hτ.1.mem_nhds h_loc_4461)).comp s hp
  refine hcomp.congr_of_eventuallyEq ?_
  filter_upwards [htend.eventually hloc] with t ht
  simp only [Function.comp_apply, ht]

private lemma meromorphic_at_comp_orbit (exists_bihomogeneous_coordinates : EquivariantRadialContraction) {U : BoundaryClosedFlags X n} (hU : U.radial_contraction_condition) {σ : ℂ → X}
    (hσ : U.matrix_orbit_condition σ) {f : X → ℂ} (hf : U.is_differentiable_function f) : MeromorphicAt (f ∘ σ) 0 := by
  have h_mem_2487 := eventually_continuous_orbit_in_chart hσ
  have han : ∀ᶠ s in 𝓝[≠] (0 : ℂ), ∀ i, AnalyticAt ℂ (fun s => U.p (σ s) i) s :=
    Filter.eventually_all.2 fun i => (hσ.2 i).eventually_analyticAt
  refine meromorphic_at_zero_of_growth ?_ ?_
  · filter_upwards [h_mem_2487, han] with s hs ha
    exact differentiable_chart_composition exists_bihomogeneous_coordinates.analytic_family_specialization_1 hU hf.1 hs.1 hs.2.1 hs.2.2
      (differentiableAt_pi.2 fun i => (ha i).differentiableAt)
  · obtain ⟨a, C, hC⟩ := hf.2
    set M := a * (U.Δ.totalDegree + 1)
    have hinv : meromorphic_growth_condition_3 fun s => ‖(MvPolynomial.eval (U.p (σ s)) U.Δ)⁻¹‖ ^ a :=
      (meromorphic_growth_condition_3.norm_growth_of_meromorphic_at (meromorphic_polynomial_along_orbit hσ U.Δ).inv).pow (fun s => norm_nonneg _) a
    have h_loc_16538 : meromorphic_growth_condition_3 fun s => exists_bounded_radical_certificate (U.p (σ s)) :=
      meromorphic_growth_condition_3.pol_100 Finset.univ (fun i s => ‖U.p (σ s) i‖ ^ 2) fun i _ =>
        (meromorphic_growth_condition_3.norm_growth_of_meromorphic_at (hσ.2 i)).pow (fun s => norm_nonneg _) 2
    have h_le_7551 : meromorphic_growth_condition_3 fun s => max C 0 * (1 + exists_bounded_radical_certificate (U.p (σ s))) ^ M := by
      refine meromorphic_growth_condition_3.mono ((meromorphic_growth_condition_3.const (le_max_right C 0)).mul
        (((meromorphic_growth_condition_3.const zero_le_one).add h_loc_16538).pow (fun s => ?_) M) (fun s => ?_))
        (Eventually.of_forall fun s => le_rfl)
      · exact add_nonneg zero_le_one (Finset.sum_nonneg fun _ _ => by positivity)
      · exact pow_nonneg (add_nonneg zero_le_one (Finset.sum_nonneg fun _ _ => by positivity)) _
    refine meromorphic_growth_condition_3.mono (hinv.mul h_le_7551 fun s => mul_nonneg (le_max_right C 0)
      (pow_nonneg (add_nonneg zero_le_one (Finset.sum_nonneg fun _ _ => by positivity)) _)) ?_
    filter_upwards [h_mem_2487] with s hs
    have hx := hs.2.1
    have hΔ : ‖MvPolynomial.eval (U.p (σ s)) U.Δ‖ ≠ 0 := norm_ne_zero_iff.2 (hU.2.1 _ hx)
    have hsq : 0 ≤ 1 + exists_bounded_radical_certificate (U.p (σ s)) := add_nonneg zero_le_one (Finset.sum_nonneg fun _ _ => by positivity)
    have e : ‖(f ∘ σ) s‖ = ‖(MvPolynomial.eval (U.p (σ s)) U.Δ)⁻¹‖ ^ a *
        (‖MvPolynomial.eval (U.p (σ s)) U.Δ‖ ^ a * ‖f (σ s)‖) := by
      rw [norm_inv, inv_pow, ← mul_assoc, inv_mul_cancel₀ (pow_ne_zero _ hΔ), one_mul]
      rfl
    rw [e]
    exact mul_le_mul_of_nonneg_left ((hC _ hx).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (pow_nonneg hsq _))) (by positivity)

private lemma exists_meromorphic_vector_factorization {r : ℕ} {w : ℂ → Space_1 r}
    (h_loc_23375 : ∀ i, MeromorphicAt (fun s => w s i) 0) (eva_108 : ∃ᶠ s in 𝓝[≠] (0 : ℂ), w s ≠ 0) :
    ∃ (m : ℤ) (V : ℂ → Space_1 r) (v : Space_1 r), (∀ s ≠ 0, ∀ i, w s i = s ^ m * V s i) ∧
      Tendsto V (𝓝[≠] 0) (𝓝 v) ∧ v ≠ 0 := by
  classical
  set S := Finset.univ.filter fun i => meromorphicOrderAt (fun s => w s i) 0 ≠ ⊤ with hS
  have h_loc_22759 : S.Nonempty := by
    by_contra hS0
    rw [Finset.not_nonempty_iff_eq_empty] at hS0
    have htop : ∀ i, ∀ᶠ s in 𝓝[≠] (0 : ℂ), w s i = 0 := by
      intro i
      have hi : i ∉ S := by simp [hS0]
      simp only [hS, Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hi
      exact meromorphicOrderAt_eq_top_iff.mp hi
    obtain ⟨s, hs, hs0⟩ := (eva_108.and_eventually (Filter.eventually_all.mpr htop)).exists
    exact hs (funext hs0)
  have hex : ∀ i, ∃ k : ℤ, i ∈ S → meromorphicOrderAt (fun s => w s i) 0 = k := by
    intro i
    by_cases hi : i ∈ S
    · have hi' : meromorphicOrderAt (fun s => w s i) 0 ≠ ⊤ := (Finset.mem_filter.mp hi).2
      obtain ⟨k, hk⟩ := WithTop.ne_top_iff_exists.mp hi'
      exact ⟨k, fun _ => hk.symm⟩
    · exact ⟨0, fun h => (hi h).elim⟩
  choose ord h_loc_11950 using hex
  obtain ⟨j₀, degree_budget, h_arg_3118⟩ := Finset.exists_mem_eq_inf' h_loc_22759 ord
  have stable_subspace_of_commuting_span : ∀ i ∈ S, ord j₀ ≤ ord i := fun i hi => h_arg_3118 ▸ Finset.inf'_le _ hi
  have hlim : ∀ i, ∃ poly_prime_of_valuation_test : ℂ, Tendsto (fun s => s ^ (-ord j₀) * w s i) (𝓝[≠] 0) (𝓝 poly_prime_of_valuation_test) ∧ (i = j₀ → poly_prime_of_valuation_test ≠ 0) := by
    intro i
    by_cases hi : i ∈ S
    · obtain ⟨g, hg, hg0, h_loc_14390⟩ := (meromorphicOrderAt_eq_int_iff (h_loc_23375 i)).mp (h_loc_11950 i hi)
      have hk : 0 ≤ ord i - ord j₀ := sub_nonneg.mpr (stable_subspace_of_commuting_span i hi)
      refine ⟨(0 : ℂ) ^ (ord i - ord j₀).toNat * g 0, ?_, fun h => ?_⟩
      · have hcont : ContinuousAt (fun s : ℂ => s ^ (ord i - ord j₀).toNat * g s) 0 :=
          (continuousAt_id.pow _).mul hg.continuousAt
        refine (hcont.tendsto.mono_left nhdsWithin_le_nhds).congr' ?_
        filter_upwards [h_loc_14390, self_mem_nhdsWithin] with s hs hs0
        have h_ne_zero_1215 : s ≠ 0 := by simpa using hs0
        rw [hs, sub_zero, smul_eq_mul, ← mul_assoc, ← zpow_add₀ h_ne_zero_1215, ← zpow_natCast,
          Int.toNat_of_nonneg hk, show -ord j₀ + ord i = ord i - ord j₀ by ring]
      · subst h
        simp [hg0]
    · refine ⟨0, ?_, fun h => (hi (h ▸ degree_budget)).elim⟩
      have hi' : meromorphicOrderAt (fun s => w s i) 0 = ⊤ := by
        simpa [hS] using hi
      apply tendsto_const_nhds.congr'
      filter_upwards [meromorphicOrderAt_eq_top_iff.mp hi'] with s hs
      simp [hs]
  choose v wed_100 using hlim
  refine ⟨ord j₀, fun s i => s ^ (-ord j₀) * w s i, v, fun s hs i => ?_,
    tendsto_pi_nhds.mpr fun i => (wed_100 i).1, fun h => (wed_100 j₀).2 rfl (congrFun h j₀)⟩
  show w s i = s ^ ord j₀ * (s ^ (-ord j₀) * w s i)
  rw [← mul_assoc, ← zpow_add₀ hs, add_neg_cancel, zpow_zero, one_mul]

private lemma log_growth_of_nonzero_limit {r : ℕ} {w V : ℂ → Space_1 r} {v : Space_1 r} {m : ℤ}
    (hwV : ∀ s ≠ 0, ∀ i, w s i = s ^ m * V s i) (hV : Tendsto V (𝓝[≠] 0) (𝓝 v)) (wed_100 : v ≠ 0) :
    complex_pullback_growth_condition w (fun y => Real.log (exists_bounded_radical_certificate y)) m := by
  have hcont : Continuous (fun y : Space_1 r => exists_bounded_radical_certificate y) := by
    unfold exists_bounded_radical_certificate
    fun_prop
  have hpos : 0 < exists_bounded_radical_certificate v := by
    obtain ⟨i, hi⟩ := Function.ne_iff.mp wed_100
    have hi' : v i ≠ 0 := hi
    unfold exists_bounded_radical_certificate
    exact Finset.sum_pos' (fun j _ => by positivity) ⟨i, Finset.mem_univ _, by positivity⟩
  have hN : Tendsto (fun s => exists_bounded_radical_certificate (V s)) (𝓝[≠] 0) (𝓝 (exists_bounded_radical_certificate v)) := (hcont.tendsto v).comp hV
  have exh_100 : Tendsto (fun s => Real.log (exists_bounded_radical_certificate (V s))) (𝓝[≠] 0) (𝓝 (Real.log (exists_bounded_radical_certificate v))) :=
    (Real.continuousAt_log hpos.ne').tendsto.comp hN
  refine ⟨|Real.log (exists_bounded_radical_certificate v)| + 1, ?_⟩
  filter_upwards [hN.eventually (lt_mem_nhds hpos), exh_100.eventually (Metric.closedBall_mem_nhds _ one_pos),
    self_mem_nhdsWithin] with s hVs hs hs0
  have h_ne_zero_1215 : s ≠ 0 := hs0
  have hs' : 0 < ‖s‖ := norm_pos_iff.mpr h_ne_zero_1215
  have h_loc_16538 : exists_bounded_radical_certificate (w s) = (‖s‖ ^ m) ^ 2 * exists_bounded_radical_certificate (V s) := by
    unfold exists_bounded_radical_certificate
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hwV s h_ne_zero_1215 i, norm_mul, norm_zpow, mul_pow]
  have local_valuation_transfer_of_variable_family : Real.log (exists_bounded_radical_certificate (w s)) - (m : ℝ) * Real.log (‖s‖ ^ 2) = Real.log (exists_bounded_radical_certificate (V s)) := by
    rw [h_loc_16538, Real.log_mul (by positivity) hVs.ne']
    simp only [Real.log_pow, Real.log_zpow]
    push_cast
    ring
  rw [local_valuation_transfer_of_variable_family]
  rw [Real.dist_eq] at hs
  linarith [abs_sub_abs_le_abs_sub (Real.log (exists_bounded_radical_certificate (V s))) (Real.log (exists_bounded_radical_certificate v))]

private lemma exists_orbit_growth_exponent (exists_bihomogeneous_coordinates : EquivariantRadialContraction) {U : BoundaryClosedFlags X n} (hU : U.radial_contraction_condition) {σ : ℂ → X}
    (hσ : U.matrix_orbit_condition σ) {B : X → ℝ} (hB : U.SeparatedBasisData B) : ∃ a : ℤ, complex_pullback_growth_condition σ B a := by
  obtain ⟨r, W, hW, h_loc_4403⟩ := hB
  set w : ℂ → Space_1 r := fun s i => W i (σ s) with hw
  have h_loc_23375 : ∀ i, MeromorphicAt (fun s => w s i) 0 := fun i =>
    meromorphic_at_comp_orbit exists_bihomogeneous_coordinates hU hσ (hW i)
  have exi_115 : ∀ᶠ s in 𝓝[≠] (0 : ℂ), σ s ∈ U.Ω := hσ.1.mono fun s hs => hs.2
  have eva_108 : ∃ᶠ s in 𝓝[≠] (0 : ℂ), w s ≠ 0 := by
    refine (exi_115.mono fun s hs => ?_).frequently
    intro h0
    have h1 := (h_loc_4403 (σ s) hs).1
    have h2 : sq_le_sum_norm_pow_sq W (σ s) = exists_bounded_radical_certificate (w s) := rfl
    rw [h2, h0] at h1
    simp [exists_bounded_radical_certificate] at h1
  obtain ⟨m, V, v, hwV, hV, wed_100⟩ := exists_meromorphic_vector_factorization h_loc_23375 eva_108
  obtain ⟨c, hc⟩ := log_growth_of_nonzero_limit hwV hV wed_100
  refine ⟨m, c, ?_⟩
  filter_upwards [hc, exi_115] with s hs h_arg_11649
  rw [(h_loc_4403 (σ s) h_arg_11649).2]
  exact hs

omit [TopologicalSpace X] in
private lemma growth_condition_zero (σ : ℂ → X) : complex_pullback_growth_condition σ 0 0 :=
  ⟨0, Eventually.of_forall fun s => by simp⟩

omit [TopologicalSpace X] in
private lemma growth_condition_add {σ : ℂ → X} {φ ψ : X → ℝ} {a b : ℝ} (hφ : complex_pullback_growth_condition σ φ a) (hψ : complex_pullback_growth_condition σ ψ b) :
    complex_pullback_growth_condition σ (φ + ψ) (a + b) := by
  obtain ⟨c, hc⟩ := hφ
  obtain ⟨c', hc'⟩ := hψ
  refine ⟨c + c', (hc.and hc').mono fun s hs => ?_⟩
  have h := abs_add_le (φ (σ s) - a * Real.log (‖s‖ ^ 2)) (ψ (σ s) - b * Real.log (‖s‖ ^ 2))
  simp only [Pi.add_apply]
  rw [show φ (σ s) + ψ (σ s) - (a + b) * Real.log (‖s‖ ^ 2) =
    (φ (σ s) - a * Real.log (‖s‖ ^ 2)) + (ψ (σ s) - b * Real.log (‖s‖ ^ 2)) by ring]
  exact h.trans (add_le_add hs.1 hs.2)

omit [TopologicalSpace X] in
private lemma growth_condition_smul {σ : ℂ → X} {φ : X → ℝ} {a : ℝ} (hφ : complex_pullback_growth_condition σ φ a) (t : ℝ) :
    complex_pullback_growth_condition σ (t • φ) (t * a) := by
  obtain ⟨c, hc⟩ := hφ
  refine ⟨|t| * c, hc.mono fun s hs => ?_⟩
  simp only [Pi.smul_apply, smul_eq_mul]
  rw [show t * φ (σ s) - t * a * Real.log (‖s‖ ^ 2) = t * (φ (σ s) - a * Real.log (‖s‖ ^ 2)) by ring, abs_mul]
  exact mul_le_mul_of_nonneg_left hs (abs_nonneg t)

theorem meromorphic_growth_principle : comparison_principle_1 := by
  intro exists_bihomogeneous_coordinates n X _ U hU
  refine ⟨fun σ hσ => ⟨fun f hf => meromorphic_at_comp_orbit exists_bihomogeneous_coordinates hU hσ hf, ?_, ?_⟩,
    fun k Y _ V ι hV hι hmaps h_loc_18213 => ⟨?_, fun f hf => DifferentialContinuity.differentiable_pullback_of_coordinates exists_bihomogeneous_coordinates hU hV hι hmaps h_loc_18213 hf, ?_, ?_⟩⟩
  · rintro φ ⟨B, B', hB, hB', rfl⟩
    obtain ⟨a, ha⟩ := exists_orbit_growth_exponent exists_bihomogeneous_coordinates hU hσ hB
    obtain ⟨b, hb⟩ := exists_orbit_growth_exponent exists_bihomogeneous_coordinates hU hσ hB'
    refine ⟨a - b, ?_⟩
    have h := growth_condition_add ha (growth_condition_smul hb (-1))
    rw [neg_one_smul, ← sub_eq_add_neg] at h
    push_cast
    convert h using 1
    ring
  · intro φ hφ
    induction hφ using Submodule.span_induction with
    | mem B hB =>
      obtain ⟨a, ha⟩ := exists_orbit_growth_exponent exists_bihomogeneous_coordinates hU hσ hB
      exact ⟨a, ha⟩
    | zero => exact ⟨0, growth_condition_zero σ⟩
    | add φ ψ _ _ hφ hψ =>
      obtain ⟨a, ha⟩ := hφ
      obtain ⟨b, hb⟩ := hψ
      exact ⟨a + b, growth_condition_add ha hb⟩
    | smul t φ _ hφ =>
      obtain ⟨a, ha⟩ := hφ
      exact ⟨t * a, growth_condition_smul ha t⟩
  · intro σ hσ
    refine ⟨?_, fun i => meromorphic_at_comp_orbit exists_bihomogeneous_coordinates hV hσ (h_loc_18213 i)⟩
    filter_upwards [eventually_eventually_nhdsWithin.2 hσ.1, self_mem_nhdsWithin] with s hs hs0
    rw [nhdsWithin_eq_nhds.2 (isOpen_compl_singleton.mem_nhds hs0)] at hs
    obtain ⟨hc, hm⟩ := hs.self_of_nhds
    exact ⟨(hι _ hm).tendsto.comp (tendsto_nhdsWithin_iff.2 ⟨hc, hs.mono fun t ht => ht.2⟩), hmaps hm⟩
  · rintro B ⟨r, W, hW, h_loc_4403⟩
    exact ⟨r, fun i => W i ∘ ι, fun i => DifferentialContinuity.differentiable_pullback_of_coordinates exists_bihomogeneous_coordinates hU hV hι hmaps h_loc_18213 (hW i),
      fun y hy => h_loc_4403 (ι y) (hmaps hy)⟩
  · intro φ hφ
    have hme_109 : ∀ B, U.SeparatedBasisData B → V.SeparatedBasisData (B ∘ ι) := fun B ⟨r, W, hW, h_loc_4403⟩ =>
      ⟨r, fun i => W i ∘ ι, fun i => DifferentialContinuity.differentiable_pullback_of_coordinates exists_bihomogeneous_coordinates hU hV hι hmaps h_loc_18213 (hW i),
        fun y hy => h_loc_4403 (ι y) (hmaps hy)⟩
    induction hφ using Submodule.span_induction with
    | mem B hB => exact Submodule.subset_span (hme_109 B hB)
    | zero => exact Submodule.zero_mem _
    | add φ ψ _ _ hφ hψ => exact Submodule.add_mem _ hφ hψ
    | smul t φ _ hφ => exact Submodule.smul_mem _ t hφ

end w_arith.PolynomialLinearAlgebra_1.FiltrationBreakpoints
