import P.DirectionalValuationData_M17190
import P.CardBoundedMultiindicesEqSumMultichoos_M64955

noncomputable section

open MeasureTheory Metric Set Filter Topology
open scoped ENNReal NNReal

namespace w_arith.PolynomialLinearAlgebra_1.valued_extension_condition_1
open Hyperbolic_1 (Space_1 exists_bounded_radical_certificate)
open MvPolynomialMapContinuity

private theorem flag_vanishing_mul_of_bounded {n : ℕ} {X : Type} (U : BoundaryClosedFlags X n) {f g : X → ℂ} {ξ : Space_1 n} {N : ℕ}
    (hf : U.flag_vanishing_condition f ξ N) (B : Space_1 n → ℝ) (hB : ContinuousAt B ξ) (hg : ∀ y ∈ U.Ω, ‖g y‖ ≤ B (U.p y)) :
    U.flag_vanishing_condition (fun y => f y * g y) ξ N := by
  obtain ⟨C, hC⟩ := hf
  refine ⟨C * (|B ξ| + 1), ?_⟩
  have hB' : ∀ᶠ ζ in 𝓝 ξ, B ζ < |B ξ| + 1 :=
    hB.eventually (gt_mem_nhds (lt_of_le_of_lt (le_abs_self _) (lt_add_one _)))
  filter_upwards [hC, hB'] with ζ hζ h_loc_10565 y hy
  have h1 := hζ y hy
  have h2 : ‖g y‖ ≤ |B ξ| + 1 := by
    have := hg y hy.1
    rw [show U.p y = ζ from hy.2] at this
    linarith
  rw [norm_mul]
  calc ‖f y‖ * ‖g y‖ ≤ ‖f y‖ * (|B ξ| + 1) := mul_le_mul_of_nonneg_left h2 (norm_nonneg _)
    _ ≤ C * ‖ζ - ξ‖ ^ N * (|B ξ| + 1) := mul_le_mul_of_nonneg_right h1 (by positivity)
    _ = C * (|B ξ| + 1) * ‖ζ - ξ‖ ^ N := by ring

private theorem flag_vanishing_finset_sum {n : ℕ} {X : Type} (U : BoundaryClosedFlags X n) {κ : Type} (t : Finset κ) (f : κ → X → ℂ)
    {ξ : Space_1 n} {N : ℕ} (hf : ∀ i ∈ t, U.flag_vanishing_condition (f i) ξ N) :
    U.flag_vanishing_condition (fun y => ∑ i ∈ t, f i y) ξ N := by
  classical
  induction t using Finset.induction_on with
  | empty => exact ⟨0, Filter.Eventually.of_forall fun ζ y _ => by simp⟩
  | insert a t ha ih =>
    obtain ⟨C, hC⟩ := hf a (Finset.mem_insert_self a t)
    obtain ⟨D, hD⟩ := ih fun i hi => hf i (Finset.mem_insert_of_mem hi)
    refine ⟨C + D, ?_⟩
    filter_upwards [hC, hD] with ζ hζ hζ' y hy
    rw [Finset.sum_insert ha]
    calc ‖f a y + ∑ i ∈ t, f i y‖ ≤ ‖f a y‖ + ‖∑ i ∈ t, f i y‖ := norm_add_le _ _
      _ ≤ C * ‖ζ - ξ‖ ^ N + D * ‖ζ - ξ‖ ^ N := add_le_add (hζ y hy) (hζ' y hy)
      _ = (C + D) * ‖ζ - ξ‖ ^ N := by ring

private theorem flag_vanishing_on_evaluation_charts {n : ℕ} {X : Type} [TopologicalSpace X] (U : BoundaryClosedFlags X n) {ι : Type} [Fintype ι]
    [DecidableEq ι] (O : Set (Space_1 n)) (σ : ι → Space_1 n → X) (hσ : ∀ b, U.evaluation_chart_condition O (σ b)) (ξ : Space_1 n)
    (hξ : ξ ∈ O) (N : ℕ) (s : X → ℂ) (hs : U.DifferentiablePointGerm s) (hs0 : ∀ b, s (σ b ξ) ≠ 0) (e : ι → X → ℂ)
    (he : ∀ a, U.DifferentiablePointGerm (e a)) (he0 : ∀ a b, e a (σ b ξ) = if a = b then 1 else 0) (g : ι → bounded_multiindices_2 n N → ℂ)
    (wed_100 : U.flag_vanishing_condition (fun y => s y * ∑ a, e a y * ∑ α, g a α * complex_monomial α.1 (U.p y - ξ)) ξ N) :
    ∀ a α, g a α = 0 := by
  intro a α
  classical
  let c : ι → (Fin n →₀ ℕ) → ℂ := fun a β => if h : β ∈ bounded_multiindices_2 n N then g a ⟨β, h⟩ else 0
  have hsum : ∀ a z, ∑ β ∈ bounded_multiindices_2 n N, c a β * complex_monomial β z = ∑ β, g a β * complex_monomial β.1 z := by
    intro a z
    rw [← Finset.sum_coe_sort]
    refine Finset.sum_congr rfl fun β _ => ?_
    simp [c, β.2]
  suffices h : ∀ a, ∀ β ∈ bounded_multiindices_2 n N, c a β = 0 by
    have := h a α.1 α.2
    simpa [c, α.2] using this
  intro a
  refine coeff_zero_of_monomial_sum_zero (c a) fun v => ?_
  rw [hsum]
  obtain ⟨C, hC⟩ := wed_100
  let ℓ : ℂ → Space_1 n := fun t => ξ + t • v
  have h_cont_3 : Continuous ℓ := continuous_const.add (continuous_id.smul continuous_const)
  have h_ne_zero_134 : ℓ 0 = ξ := by simp [ℓ]
  have h_loc_22497 : Tendsto ℓ (𝓝 0) (𝓝 ξ) := h_ne_zero_134 ▸ h_cont_3.tendsto 0
  have hO : ∀ᶠ t in 𝓝 (0 : ℂ), ℓ t ∈ O := h_loc_22497 (((hσ a).1).mem_nhds hξ)
  let q : ι → Polynomial ℂ := fun a =>
    ∑ β, Polynomial.C (g a β * complex_monomial β.1 v) * Polynomial.X ^ (∑ i, β.1 i)
  have h_loc_5649 : ∀ a t, (q a).eval t = ∑ β, g a β * complex_monomial β.1 (t • v) := by
    intro a t
    simp only [q, Polynomial.eval_finsetSum, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
      Polynomial.eval_X, complex_monomial_smul]
    exact Finset.sum_congr rfl fun β _ => by ring
  have hcont : ∀ (f : X → ℂ), U.DifferentiablePointGerm f → ∀ b, ContinuousAt (fun t => f (σ b (ℓ t))) 0 := by
    intro f hf b
    have h1 : ContinuousAt (f ∘ σ b) ξ :=
      ((hf O (σ b) (hσ b)).continuousOn).continuousAt (((hσ b).1).mem_nhds hξ)
    exact h1.comp_of_eq h_cont_3.continuousAt h_ne_zero_134
  have key := polynomial_family_vanishing_criterion N q ?_ (fun b t => s (σ b (ℓ t))) (fun a b t => e a (σ b (ℓ t)))
    (fun b => hcont s hs b) (fun b => by simpa [h_ne_zero_134] using hs0 b) (fun a b => hcont (e a) (he a) b)
    (fun a b => by simpa [h_ne_zero_134] using he0 a b) ?_ a
  · have := congrArg (Polynomial.eval 1) key
    rw [h_loc_5649] at this
    simpa using this
  · intro a d hd
    simp only [q, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
    refine Finset.sum_eq_zero fun β _ => ?_
    have := (mem_bounded_multiindices_iff_1 β.1).1 β.2
    simp [show d ≠ ∑ i, (β : Fin n →₀ ℕ) i by omega]
  · intro b
    refine ⟨C * ‖v‖ ^ N, ?_⟩
    filter_upwards [h_loc_22497.eventually hC, hO] with t ht h_mem_1748
    have hmem : σ b (ℓ t) ∈ U.exists_nearby_value_with_bounded_finset (ℓ t) := ⟨((hσ b).2.2 _ h_mem_1748).1, ((hσ b).2.2 _ h_mem_1748).2⟩
    have hp : U.p (σ b (ℓ t)) - ξ = t • v := by
      rw [((hσ b).2.2 _ h_mem_1748).2]; simp [ℓ]
    have := ht _ hmem
    simp only [hp] at this
    have hlt : ℓ t - ξ = t • v := by simp [ℓ]
    rw [hlt, norm_smul, mul_pow] at this
    simp only [h_loc_5649]
    linarith

private theorem simultaneous_chart_vanishing {n : ℕ} {X : Type} [TopologicalSpace X] (U : BoundaryClosedFlags X n) {r : ℕ} {ι : Type}
    [Fintype ι] [DecidableEq ι] (N : ℕ) (ξ : Fin r → Space_1 n) (O : Fin r → Set (Space_1 n))
    (σ : Fin r → ι → Space_1 n → X) (hσ : ∀ j b, U.evaluation_chart_condition (O j) (σ j b)) (hξ : ∀ j, ξ j ∈ O j)
    (s : Fin r → X → ℂ) (hs : ∀ j, U.DifferentiablePointGerm (s j)) (hs0 : ∀ j b, s j (σ j b (ξ j)) ≠ 0)
    (intermediate_field_valuation_condition_holds_3 : ∀ i j, i < j → U.flag_vanishing_condition (s j) (ξ i) N) (e : Fin r → ι → X → ℂ) (he : ∀ j a, U.DifferentiablePointGerm (e j a))
    (he0 : ∀ j a b, e j a (σ j b (ξ j)) = if a = b then 1 else 0) (B : Fin r → ι → Space_1 n → ℝ)
    (hB : ∀ j a, Continuous (B j a)) (heB : ∀ j a, ∀ y ∈ U.Ω, ‖e j a y‖ ≤ B j a (U.p y)) :
    LinearIndependent ℂ (fun x : Fin r × ι × bounded_multiindices_2 n N =>
      fun y => s x.1 y * e x.1 x.2.1 y * complex_monomial x.2.2.1 (U.p y - ξ x.1)) := by
  rw [Fintype.linearIndependent_iff]
  intro g hg
  set F : Fin r × ι × bounded_multiindices_2 n N → X → ℂ :=
    fun x y => s x.1 y * e x.1 x.2.1 y * complex_monomial x.2.2.1 (U.p y - ξ x.1) with hF
  have hg' : ∀ y, ∑ x, g x * F x y = 0 := by
    intro y
    have := congrFun hg y
    simpa [Finset.sum_apply] using this
  suffices h : ∀ j : Fin r, ∀ a α, g (j, a, α) = 0 by
    intro x; exact h x.1 x.2.1 x.2.2
  intro j
  induction j using WellFoundedLT.induction with
  | _ j ih =>
  have hsplit : ∀ y, (∑ x, if x.1 = j then g x * F x y else 0) =
      -∑ x, if j < x.1 then g x * F x y else 0 := by
    intro y
    rw [eq_neg_iff_add_eq_zero, ← Finset.sum_add_distrib]
    refine Eq.trans (Finset.sum_congr rfl fun x _ => ?_) (hg' y)
    rcases lt_trichotomy x.1 j with h | h | h
    · have : g x = 0 := ih x.1 h x.2.1 x.2.2
      simp [this]
    · simp [h]
    · simp [h, h.ne']
  have hH : U.flag_vanishing_condition (fun y => ∑ x, if j < x.1 then g x * F x y else 0) (ξ j) N := by
    refine flag_vanishing_finset_sum U _ _ fun x _ => ?_
    by_cases h : j < x.1
    · simp only [h, ↓reduceIte]
      have h1 := flag_vanishing_mul_of_bounded U (intermediate_field_valuation_condition_holds_3 j x.1 h)
        (fun ζ => ‖g x‖ * B x.1 x.2.1 ζ * ‖complex_monomial x.2.2.1 (ζ - ξ x.1)‖) (by
          refine Continuous.continuousAt ?_
          refine (continuous_const.mul (hB _ _)).mul (continuous_norm.comp ?_)
          unfold complex_monomial
          fun_prop)
        (g := fun y => g x * e x.1 x.2.1 y * complex_monomial x.2.2.1 (U.p y - ξ x.1)) (by
          intro y hy
          rw [norm_mul, norm_mul]
          gcongr
          exact heB _ _ y hy)
      refine (congrArg (fun f => U.flag_vanishing_condition f (ξ j) N) ?_).mp h1
      funext y; simp only [hF]; ring
    · simp only [h, ↓reduceIte]
      exact ⟨0, Filter.Eventually.of_forall fun ζ y _ => by simp⟩
  have hG : U.flag_vanishing_condition (fun y => s j y * ∑ a, e j a y * ∑ α, g (j, a, α) * complex_monomial α.1 (U.p y - ξ j))
      (ξ j) N := by
    obtain ⟨C, hC⟩ := hH
    refine ⟨C, ?_⟩
    filter_upwards [hC] with ζ hζ y hy
    have h1 := hζ y hy
    rw [← norm_neg, ← hsplit y] at h1
    convert h1 using 2
    rw [Fintype.sum_prod_type, Finset.sum_eq_single j]
    · simp only [↓reduceIte, Fintype.sum_prod_type, hF, Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun α _ => by ring
    · intro b _ hb; simp [hb]
    · intro h; exact absurd (Finset.mem_univ j) h
  exact flag_vanishing_on_evaluation_charts U (O j) (σ j) (hσ j) (ξ j) (hξ j) N (s j) (hs j) (hs0 j) (e j) (he j) (he0 j)
    (fun a α => g (j, a, α)) hG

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

private theorem radical_certificate_nonneg_2 {d : ℕ} (z : Space_1 d) : 0 ≤ exists_bounded_radical_certificate z := by
  unfold exists_bounded_radical_certificate; positivity

private theorem translated_growth_weight_le {d N : ℕ} (α : Fin d →₀ ℕ) (hα : ∑ i, α i ≤ N) (z ξ : Space_1 d) :
    ‖complex_monomial α (z - ξ)‖ ^ 2 ≤ (2 * (1 + exists_bounded_radical_certificate ξ)) ^ N * (1 + exists_bounded_radical_certificate z) ^ N := by
  have hw : ∀ w : Space_1 d, ‖complex_monomial α w‖ ^ 2 ≤ (1 + exists_bounded_radical_certificate w) ^ (∑ i, α i) := by
    intro w
    rw [complex_monomial, norm_prod, ← Finset.prod_pow, ← Finset.prod_pow_eq_pow_sum]
    refine Finset.prod_le_prod₀ (fun i _ => by positivity) fun i _ => ?_
    rw [norm_pow, ← pow_mul, mul_comm, pow_mul]
    refine pow_le_pow_left₀ (by positivity) ?_ _
    have : ‖w i‖ ^ 2 ≤ exists_bounded_radical_certificate w := by
      unfold exists_bounded_radical_certificate
      exact Finset.single_le_sum (f := fun j => ‖w j‖ ^ 2) (fun j _ => by positivity) (Finset.mem_univ i)
    linarith
  have h2 : 1 + exists_bounded_radical_certificate (z - ξ) ≤ 2 * (1 + exists_bounded_radical_certificate ξ) * (1 + exists_bounded_radical_certificate z) := by
    have h3 : exists_bounded_radical_certificate (z - ξ) ≤ 2 * exists_bounded_radical_certificate z + 2 * exists_bounded_radical_certificate ξ := by
      unfold exists_bounded_radical_certificate
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun i _ => ?_
      have := norm_sub_le (z i) (ξ i)
      have h0 : 0 ≤ ‖(z - ξ) i‖ := norm_nonneg _
      simp only [Pi.sub_apply] at h0 ⊢
      nlinarith [norm_nonneg (z i), norm_nonneg (ξ i), sq_nonneg (‖z i‖ - ‖ξ i‖)]
    nlinarith [radical_certificate_nonneg_2 z, radical_certificate_nonneg_2 ξ, mul_nonneg (radical_certificate_nonneg_2 z) (radical_certificate_nonneg_2 ξ)]
  calc ‖complex_monomial α (z - ξ)‖ ^ 2 ≤ (1 + exists_bounded_radical_certificate (z - ξ)) ^ (∑ i, α i) := hw _
    _ ≤ (1 + exists_bounded_radical_certificate (z - ξ)) ^ N := pow_le_pow_right₀ (by linarith [radical_certificate_nonneg_2 (z - ξ)]) hα
    _ ≤ (2 * (1 + exists_bounded_radical_certificate ξ) * (1 + exists_bounded_radical_certificate z)) ^ N := pow_le_pow_left₀ (by linarith [radical_certificate_nonneg_2 (z - ξ)]) h2 _
    _ = (2 * (1 + exists_bounded_radical_certificate ξ)) ^ N * (1 + exists_bounded_radical_certificate z) ^ N := mul_pow _ _ _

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

private theorem exists_continuous_majorant {n : ℕ} {X : Type} [TopologicalSpace X] (U : BoundaryClosedFlags X n) {f : X → ℂ} (c : ℕ)
    (hf : f ∈ U.derivation_coordinate_valuation ((c : ℝ) • U.α)) :
    ∃ B : Space_1 n → ℝ, Continuous B ∧ ∀ y ∈ U.Ω, ‖f y‖ ≤ B (U.p y) := by
  obtain ⟨-, -, C, hC⟩ := hf
  refine ⟨fun ζ => 1 + C * (1 + exists_bounded_radical_certificate ζ) ^ c, by unfold exists_bounded_radical_certificate; fun_prop, fun y hy => ?_⟩
  have h1 := hC y hy
  have h2 : Real.exp (((c : ℝ) • U.α) y) = (1 + exists_bounded_radical_certificate (U.p y)) ^ c := by
    rw [Pi.smul_apply, smul_eq_mul, Real.exp_nat_mul, BoundaryClosedFlags.α, Real.exp_log (by linarith [radical_certificate_nonneg_2 (U.p y)])]
  rw [h2] at h1
  nlinarith [sq_nonneg (‖f y‖ - 1)]

private theorem translated_monomial_germ_and_bound {n : ℕ} {X : Type} [TopologicalSpace X] (U : BoundaryClosedFlags X n) (hl : EquivariantRadialContraction) (hU : U.radial_contraction_condition)
    {N : ℕ} (α : Fin n →₀ ℕ) (hα : ∑ i, α i ≤ N) (ξ : Space_1 n) :
    U.DifferentiablePointGerm (fun y => complex_monomial α (U.p y - ξ)) ∧
      ∃ C : ℝ, ∀ y ∈ U.Ω, ‖complex_monomial α (U.p y - ξ)‖ ^ 2 ≤ C * Real.exp (((N : ℝ) • U.α) y) := by
  refine ⟨?_, (2 * (1 + exists_bounded_radical_certificate ξ)) ^ N, fun y _ => ?_⟩
  · have h := ((hl.germ_control_of_bounded_norm n X U hU).1 (∏ i, (MvPolynomial.X i - MvPolynomial.C (ξ i)) ^ (α i))).1
    have heq : (fun y => MvPolynomial.eval (U.p y) (∏ i, (MvPolynomial.X i - MvPolynomial.C (ξ i)) ^ (α i))) =
        fun y => complex_monomial α (U.p y - ξ) := by
      funext y; simp [complex_monomial]
    rwa [heq] at h
  · rw [Pi.smul_apply, smul_eq_mul, Real.exp_nat_mul, BoundaryClosedFlags.α, Real.exp_log (by linarith [radical_certificate_nonneg_2 (U.p y)])]
    exact translated_growth_weight_le α hα _ _

theorem local_continuity_condition_holds : continuous_map_of_differentiable_chart := by
  intro hl hc _ n μ r X _ U Λ ξ hU hΛ hξ
  classical
  have hS : U.radial_contraction_condition := hU.1
  have hαt : U.IsMeromorphicUnitAtCusp U.α := Submodule.subset_span (hl.germ_control_of_bounded_norm (n + 1) X U hS).2.2.2.2.2.2.1
  choose hΔ k hk σ' h_arg_13001 h_arg_10599 h_arg_13156 using hξ
  set K₀ := ∏ i, k i with hK₀
  have h_lt_245 : 0 < K₀ := Finset.prod_pos fun i _ => hk i
  have hex : ∀ i, k i * (K₀ / k i) = K₀ := fun i => Nat.mul_div_cancel' (Finset.dvd_prod_of_mem _ (Finset.mem_univ i))
  have h_lt_1008 : ∀ i, 0 < K₀ / k i := fun i => by
    rcases Nat.eq_zero_or_pos (K₀ / k i) with h | h
    · have := hex i; rw [h, mul_zero] at this; omega
    · exact h
  have hball : ∀ i, ∃ ρ > 0, ∀ ζ ∈ ball (ξ i) ρ, MvPolynomial.eval ζ U.Δ ≠ 0 := fun i =>
    Metric.isOpen_iff.1 (isOpen_ne_fun (MvPolynomial.continuous_eval U.Δ) continuous_const) (ξ i) (hΔ i)
  choose ρ hρ h_arg_1402 using hball
  have h_loc_20222 := (hl.analytic_family_specialization_1 (n + 1) X U hS).2.2.1
  choose σ hσ hbij using fun i => h_loc_20222 (ball (ξ i) (ρ i)) isOpen_ball (convex_ball _ _) (h_arg_1402 i)
  have exists_ad_nilpotent_eigenvector_of_row_pairings : ∀ i b, σ i b (ξ i) ∈ U.exists_nearby_value_with_bounded_finset (ξ i) := fun i b =>
    ⟨((hσ i b).2.2 (ξ i) (mem_ball_self (hρ i))).1, ((hσ i b).2.2 (ξ i) (mem_ball_self (hρ i))).2⟩
  obtain ⟨c, hsep⟩ := hc.separation (n + 1) X U hS
  choose e h_mem_1277 he1 he0 using fun i b => hsep (σ i b (ξ i)) (exists_ad_nilpotent_eigenvector_of_row_pairings i b).1
  have h_loc_13553 : ∀ i a b, e i a (σ i b (ξ i)) = if a = b then 1 else 0 := by
    intro i a b
    by_cases hab : a = b
    · subst hab; simp [he1]
    · simp only [hab, ↓reduceIte]
      refine he0 i a _ ⟨(exists_ad_nilpotent_eigenvector_of_row_pairings i b).1, ?_⟩ fun h => hab ?_
      · rw [(exists_ad_nilpotent_eigenvector_of_row_pairings i a).2]; exact (exists_ad_nilpotent_eigenvector_of_row_pairings i b).2
      · exact ((hbij i (ξ i) (mem_ball_self (hρ i))).injOn (Set.mem_univ b) (Set.mem_univ a) h).symm
  choose B hBc h_loc_22652 using fun i a => exists_continuous_majorant U c (h_mem_1277 i a)
  have hφ : U.IsMeromorphicUnitAtCusp (Λ + (μ : ℝ) • U.α) := Submodule.add_mem _ hΛ (Submodule.smul_mem _ _ hαt)
  refine cusp_dimension_estimate U hl hS _ hφ _ K₀ c h_lt_245 fun m hm => ?_
  set N := m * K₀ * μ with hN
  let s : Fin r → X → ℂ := fun i y => σ' i y ^ (m * (K₀ / k i))
  have h_mem_2222 : ∀ i, s i ∈ U.derivation_coordinate_valuation (((m * K₀ : ℕ) : ℝ) • Λ) := by
    intro i
    have h := pow_mem_derivation_coordinate_valuation_smul U (h_arg_13001 i) (m * (K₀ / k i)) (Nat.mul_pos hm (h_lt_1008 i))
    have hw : ((m * (K₀ / k i) : ℕ) : ℝ) • ((k i : ℝ) • Λ) = ((m * K₀ : ℕ) : ℝ) • Λ := by
      have uniform_intermediate_valuation_condition_1 : m * (K₀ / k i) * k i = m * K₀ := by rw [mul_assoc, mul_comm (K₀ / k i), hex i]
      rw [smul_smul, ← Nat.cast_mul, uniform_intermediate_valuation_condition_1]
    rwa [hw] at h
  have hs0 : ∀ i b, s i (σ i b (ξ i)) ≠ 0 := fun i b => pow_ne_zero _ (h_arg_10599 i _ (exists_ad_nilpotent_eigenvector_of_row_pairings i b))
  have intermediate_field_valuation_condition_holds_3 : ∀ i j, i < j → U.flag_vanishing_condition (s j) (ξ i) N := by
    intro i j hij
    obtain ⟨C, hC⟩ := h_arg_13156 j i hij
    refine ⟨C ^ (m * (K₀ / k j)), ?_⟩
    filter_upwards [hC] with ζ hζ y hy
    have h1 := hζ y hy
    simp only [s, norm_pow]
    calc ‖σ' j y‖ ^ (m * (K₀ / k j)) ≤ (C * ‖ζ - ξ i‖ ^ (k j * μ)) ^ (m * (K₀ / k j)) :=
          pow_le_pow_left₀ (norm_nonneg _) h1 _
      _ = C ^ (m * (K₀ / k j)) * ‖ζ - ξ i‖ ^ N := by
          rw [mul_pow, ← pow_mul, hN]
          congr 2
          conv_rhs => rw [← hex j]
          ring
  have hli := simultaneous_chart_vanishing U N ξ (fun i => ball (ξ i) (ρ i)) σ hσ (fun i => mem_ball_self (hρ i))
    s (fun i => (h_mem_2222 i).1) hs0 intermediate_field_valuation_condition_holds_3 e (fun i a => (h_mem_1277 i a).1) h_loc_13553 B hBc h_loc_22652
  set ψ : X → ℝ := ((m * K₀ : ℕ) : ℝ) • (Λ + (μ : ℝ) • U.α) + (c : ℝ) • U.α with hψ
  have h_loc_792 : U.IsMeromorphicUnitAtCusp ψ :=
    Submodule.add_mem _ (Submodule.smul_mem _ _ hφ) (Submodule.smul_mem _ _ hαt)
  have hmem : ∀ x : Fin r × Fin U.finrank_adjoin_le_card_of_galois_labels × bounded_multiindices_2 (n + 1) N,
      (fun y => s x.1 y * e x.1 x.2.1 y * complex_monomial x.2.2.1 (U.p y - ξ x.1)) ∈ U.derivation_coordinate_valuation ψ := by
    intro x
    have exists_weighted_homogeneous_monic_relation : ∑ i, x.2.2.1 i ≤ N := ((mem_bounded_multiindices_iff_1 _).1 x.2.2.2).le
    obtain ⟨h_le_3312, hmb⟩ := translated_monomial_germ_and_bound U hl hS x.2.2.1 exists_weighted_homogeneous_monic_relation (ξ x.1)
    obtain ⟨-, -, ind_102, hCe⟩ := h_mem_1277 x.1 x.2.1
    have h := mul_mem_of_exponential_bound U (mul_mem_of_exponential_bound U (h_mem_2222 x.1) (h_mem_1277 x.1 x.2.1).1 ⟨ind_102, hCe⟩) h_le_3312 hmb
    have hw : ((m * K₀ : ℕ) : ℝ) • Λ + (c : ℝ) • U.α + (N : ℝ) • U.α = ψ := by
      funext y; simp only [hψ, hN, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; push_cast; ring
    rwa [hw] at h
  have hcard := independent_function_family_bound U hl hS h_loc_792 _ hli hmem
  have h_loc_18314 := pow_le_factorial_mul_card (n + 1) N (Nat.succ_pos n)
  simp only [Fintype.card_prod, Fintype.card_fin, Fintype.card_coe] at hcard
  have log_height_nat_cast_le_finrank_mul : r * U.finrank_adjoin_le_card_of_galois_labels * μ ^ (n + 1) * (m * K₀) ^ (n + 1) ≤ (n + 1).factorial * dim (U.derivation_coordinate_valuation ψ) := by
    calc r * U.finrank_adjoin_le_card_of_galois_labels * μ ^ (n + 1) * (m * K₀) ^ (n + 1) = r * U.finrank_adjoin_le_card_of_galois_labels * N ^ (n + 1) := by rw [hN]; ring
      _ ≤ r * U.finrank_adjoin_le_card_of_galois_labels * ((n + 1).factorial * (bounded_multiindices_2 (n + 1) N).card) := Nat.mul_le_mul_left _ h_loc_18314
      _ = (n + 1).factorial * (r * (U.finrank_adjoin_le_card_of_galois_labels * (bounded_multiindices_2 (n + 1) N).card)) := by ring
      _ ≤ (n + 1).factorial * dim (U.derivation_coordinate_valuation ψ) := Nat.mul_le_mul_left _ hcard
  exact_mod_cast log_height_nat_cast_le_finrank_mul

end w_arith.PolynomialLinearAlgebra_1.valued_extension_condition_1
