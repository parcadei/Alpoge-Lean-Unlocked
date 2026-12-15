import P.LaurentSeriesSmulEqMul_M45309
import P.AevalPderivPolynomialAeval_M24923

noncomputable section

namespace w_arith.PolynomialLinearAlgebra_1.ConePolynomialSystem

open MeasureTheory Set Filter Topology Metric Polynomial
open scoped LaurentSeries ENNReal ComplexOrder
open Genus_1 ArithmeticProducts
open Hyperbolic_1 (Space_1 exists_bounded_radical_certificate)
open Genus_1 ArithmeticProducts
open Hyperbolic_1 (Space_1 exists_bounded_radical_certificate)

namespace linear_independence_of_height_conditions

variable {Y : Type} [TopologicalSpace Y] {g : ℕ}

theorem modular_fiber_iff {F : BoundaryClosedFlags Y 1} {N : ℕ} {ξ : Space_1 N} {y : Fin N → Y} :
    y ∈ (exists_joint_modular_model F N).exists_nearby_value_with_bounded_finset ξ ↔ ∀ j, y j ∈ F.Ω ∧ F.p (y j) 0 = ξ j := by
  simp only [BoundaryClosedFlags.exists_nearby_value_with_bounded_finset, exists_joint_modular_model, Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_preimage,
    Set.mem_singleton_iff, funext_iff]
  exact ⟨fun h j => ⟨h.1 j, h.2 j⟩, fun h => ⟨fun j => (h j).1, fun j => (h j).2⟩⟩

theorem constant_eq_zero_of_valuation_lt_one (ξ : Space_1 1) : (fun _ : Fin 1 => ξ 0) = ξ :=
  funext fun i => by rw [Subsingleton.elim i 0]

theorem mem_constant_fiber {F : BoundaryClosedFlags Y 1} {t : ℂ} {x : Y} :
    x ∈ F.exists_nearby_value_with_bounded_finset (fun _ => t) ↔ x ∈ F.Ω ∧ F.p x 0 = t := by
  simp only [BoundaryClosedFlags.exists_nearby_value_with_bounded_finset, Set.mem_inter_iff, Set.mem_preimage, Set.mem_singleton_iff]
  constructor
  · rintro ⟨h1, h2⟩; exact ⟨h1, congrFun h2 0⟩
  · rintro ⟨h1, h2⟩; exact ⟨h1, by rw [← constant_eq_zero_of_valuation_lt_one (F.p x), h2]⟩

theorem exists_chart_eventually_left_inverse (l : EquivariantRadialContraction) {F : BoundaryClosedFlags Y 1} (hF : F.radial_contraction_condition) {x : Y} (hx : x ∈ F.Ω) :
    ∃ O τ, F.evaluation_chart_condition O τ ∧ F.p x ∈ O ∧ τ (F.p x) = x ∧
      ∀ᶠ x' in 𝓝[F.Ω] x, τ (F.p x') = x' := by
  obtain ⟨-, -, -, exi_115, h_loc_23680, -⟩ := l.analytic_family_specialization_1 1 Y F hF
  obtain ⟨O, τ, hs, hO, hτ, -⟩ := (h_loc_23680 0).1 (fun O σ _ => differentiableOn_const 0) x hx
  refine ⟨O, τ, hs, hO, hτ, ?_⟩
  have := exi_115 O τ hs (F.p x) hO
  rwa [hτ] at this

theorem modular_model_evaluation_condition {F : BoundaryClosedFlags Y 1} {N : ℕ} {h_loc_21430 : Set (Space_1 1)} {τ : Space_1 1 → Y}
    {O : Set (Space_1 N)} {σ : Space_1 N → Fin N → Y} (h₀ : F.evaluation_chart_condition h_loc_21430 τ)
    (h : (exists_joint_modular_model F N).evaluation_chart_condition O σ) :
    (exists_joint_modular_model F (N + 1)).evaluation_chart_condition {ξ | (fun _ => ξ 0) ∈ h_loc_21430 ∧ Fin.tail ξ ∈ O}
      (fun ξ => Fin.cons (τ fun _ => ξ 0) (σ (Fin.tail ξ))) := by
  have hc0 : Continuous fun ξ : Space_1 (N + 1) => (fun _ : Fin 1 => ξ 0) :=
    continuous_pi fun _ => continuous_apply 0
  have hct : Continuous fun ξ : Space_1 (N + 1) => Fin.tail ξ :=
    continuous_pi fun j => continuous_apply j.succ
  refine ⟨(h₀.1.preimage hc0).inter (h.1.preimage hct), ?_, ?_⟩
  · refine continuousOn_pi.2 fun j => ?_
    refine Fin.cases ?_ (fun k => ?_) j
    · have := h₀.2.1.comp hc0.continuousOn
        (s := {ξ : Space_1 (N + 1) | (fun _ => ξ 0) ∈ h_loc_21430 ∧ Fin.tail ξ ∈ O}) (fun ξ hξ => hξ.1)
      simpa [Function.comp_def] using this
    · simpa using (continuousOn_pi.1 (h.2.1.comp hct.continuousOn (fun ξ hξ => hξ.2))) k
  · intro ξ hξ
    have h0 := h₀.2.2 _ hξ.1
    have h1 := h.2.2 _ hξ.2
    simp only [exists_joint_modular_model, Set.mem_ofPred_eq] at h1 ⊢
    refine ⟨fun j => Fin.cases h0.1 (fun k => h1.1 k) j,
      funext fun j => Fin.cases ?_ (fun k => ?_) j⟩
    · simp [h0.2]
    · simpa [Fin.tail] using congrFun h1.2 k


theorem fin_one_const_eq (F : BoundaryClosedFlags Y 1) (x : Y) : (fun _ : Fin 1 => F.p x 0) = F.p x := constant_eq_zero_of_valuation_lt_one _

theorem continuous_on_model_projection (l : EquivariantRadialContraction) {F : BoundaryClosedFlags Y 1} (hF : F.radial_contraction_condition) (N : ℕ) :
    ContinuousOn (exists_joint_modular_model F N).p (exists_joint_modular_model F N).Ω := by
  obtain ⟨hpc, -⟩ := l.analytic_family_specialization_1 1 Y F hF
  refine continuousOn_pi.2 fun j => ?_
  exact (continuous_apply 0).comp_continuousOn
    (hpc.comp (continuous_apply j).continuousOn fun y hy => hy j)

theorem exists_local_inverse_section (l : EquivariantRadialContraction) {F : BoundaryClosedFlags Y 1} (hF : F.radial_contraction_condition) :
    ∀ (N : ℕ) (y : Fin N → Y), y ∈ (exists_joint_modular_model F N).Ω → ∃ O σ, (exists_joint_modular_model F N).evaluation_chart_condition O σ ∧
      (exists_joint_modular_model F N).p y ∈ O ∧ σ ((exists_joint_modular_model F N).p y) = y ∧
      ∀ᶠ y' in 𝓝[(exists_joint_modular_model F N).Ω] y, σ ((exists_joint_modular_model F N).p y') = y'
  | 0, y, _ => ⟨univ, fun _ => y, ⟨isOpen_univ, continuousOn_const,
      fun _ _ => ⟨fun j => j.elim0, Subsingleton.elim _ _⟩⟩, trivial, rfl,
      Eventually.of_forall fun _ => Subsingleton.elim _ _⟩
  | N + 1, y, hy => by
    obtain ⟨h_loc_21430, τ, h₀, h_loc_11990, hτ, h_loc_23568⟩ := exists_chart_eventually_left_inverse l hF (hy 0)
    obtain ⟨O, σ, h, hO, hσ, exi_115⟩ := exists_local_inverse_section l hF N (Fin.tail y) (fun j => hy j.succ)
    have hp0 : ∀ y' : Fin (N + 1) → Y, (fun _ : Fin 1 => (exists_joint_modular_model F (N + 1)).p y' 0) = F.p (y' 0) :=
      fun y' => fin_one_const_eq F (y' 0)
    have exists_ad_nilpotent_eigenvector_of_row_pairings : ∀ y' : Fin (N + 1) → Y, Fin.tail ((exists_joint_modular_model F (N + 1)).p y') =
      (exists_joint_modular_model F N).p (Fin.tail y') := fun _ => rfl
    refine ⟨_, _, modular_model_evaluation_condition h₀ h, ⟨by rw [hp0]; exact h_loc_11990, by rw [exists_ad_nilpotent_eigenvector_of_row_pairings]; exact hO⟩, ?_, ?_⟩
    · simp only [hp0, exists_ad_nilpotent_eigenvector_of_row_pairings, hτ, hσ, Fin.cons_self_tail]
    · have t0 : Tendsto (fun y' : Fin (N + 1) → Y => y' 0) (𝓝[(exists_joint_modular_model F (N + 1)).Ω] y)
          (𝓝[F.Ω] (y 0)) :=
        (continuous_apply 0).continuousWithinAt.tendsto_nhdsWithin fun y' hy' => hy' 0
      have tt : Tendsto (fun y' : Fin (N + 1) → Y => Fin.tail y') (𝓝[(exists_joint_modular_model F (N + 1)).Ω] y)
          (𝓝[(exists_joint_modular_model F N).Ω] (Fin.tail y)) :=
        (continuous_pi fun j => continuous_apply j.succ).continuousWithinAt.tendsto_nhdsWithin
          fun y' hy' j => hy' j.succ
      filter_upwards [t0.eventually h_loc_23568, tt.eventually exi_115] with y' h1 h2
      simp only [hp0, exists_ad_nilpotent_eigenvector_of_row_pairings, h1, h2, Fin.cons_self_tail]

theorem continuous_on_of_differentiable_germ (l : EquivariantRadialContraction) {F : BoundaryClosedFlags Y 1} (hF : F.radial_contraction_condition) {N : ℕ}
    {G : (Fin N → Y) → ℂ} (hG : (exists_joint_modular_model F N).DifferentiablePointGerm G) : ContinuousOn G (exists_joint_modular_model F N).Ω := by
  intro y hy
  obtain ⟨O, σ, hs, hO, hσ, exi_115⟩ := exists_local_inverse_section l hF N y hy
  have hc : ContinuousAt (G ∘ σ) ((exists_joint_modular_model F N).p y) :=
    (hG O σ hs).continuousOn.continuousAt (hs.1.mem_nhds hO)
  have := hc.comp_continuousWithinAt (continuous_on_model_projection l hF N y hy)
  refine this.congr_of_eventuallyEq (exi_115.mono fun y' h => ?_) ?_
  · simp [h]
  · simp [hσ]

theorem differentiable_germ_linear_combination_3 {X : Type} [TopologicalSpace X] {n : ℕ} {U : BoundaryClosedFlags X n} {ι : Type}
    (s : Finset ι) {f : ι → X → ℂ} (hf : ∀ i, U.DifferentiablePointGerm (f i)) : U.DifferentiablePointGerm fun x => ∑ i ∈ s, f i x :=
  fun O σ h => by
    have : (fun x => ∑ i ∈ s, f i x) ∘ σ = fun ξ => ∑ i ∈ s, (f i ∘ σ) ξ := rfl
    rw [this]; exact DifferentiableOn.fun_sum fun i _ => hf i O σ h

theorem differentiable_point_germ_mul_1 {X : Type} [TopologicalSpace X] {n : ℕ} {U : BoundaryClosedFlags X n} {f g : X → ℂ}
    (hf : U.DifferentiablePointGerm f) (hg : U.DifferentiablePointGerm g) : U.DifferentiablePointGerm fun x => f x * g x :=
  fun O σ h => (hf O σ h).mul (hg O σ h)

theorem differentiable_point_germ_const {X : Type} [TopologicalSpace X] {n : ℕ} {U : BoundaryClosedFlags X n} (c : ℂ) :
    U.DifferentiablePointGerm fun _ => c := fun _ _ _ => differentiableOn_const c

theorem differentiable_point_germ_sub {X : Type} [TopologicalSpace X] {n : ℕ} {U : BoundaryClosedFlags X n} {f g : X → ℂ}
    (hf : U.DifferentiablePointGerm f) (hg : U.DifferentiablePointGerm g) : U.DifferentiablePointGerm fun x => f x - g x :=
  fun O σ h => (hf O σ h).sub (hg O σ h)

theorem differentiable_germ_fin_cons (l : EquivariantRadialContraction) {F : BoundaryClosedFlags Y 1} (hF : F.radial_contraction_condition) {N : ℕ}
    {G : (Fin (N + 1) → Y) → ℂ} (hG : (exists_joint_modular_model F (N + 1)).DifferentiablePointGerm G) {y' : Fin N → Y}
    (hy' : y' ∈ (exists_joint_modular_model F N).Ω) : F.DifferentiablePointGerm fun frame_residual => G (Fin.cons frame_residual y') := by
  intro h_loc_21430 τ h₀
  obtain ⟨O, σ, h, hO, hσ, -⟩ := exists_local_inverse_section l hF N y' hy'
  have hd := hG _ _ (modular_model_evaluation_condition h₀ h)
  let L : Space_1 1 → Space_1 (N + 1) := fun ξ => Fin.cons (ξ 0) ((exists_joint_modular_model F N).p y')
  have hL : Differentiable ℂ L := by
    refine differentiable_pi.2 fun j => Fin.cases ?_ (fun k => ?_) j
    · simpa [L] using differentiable_apply (𝕜 := ℂ) (F' := fun _ : Fin 1 => ℂ) 0
    · simp [L]
  refine (hd.comp hL.differentiableOn fun ξ hξ => ?_).congr fun ξ hξ => ?_
  · simp only [L, Set.mem_ofPred_eq, Fin.cons_zero, Fin.tail_cons, constant_eq_zero_of_valuation_lt_one]
    exact ⟨hξ, hO⟩
  · simp [L, constant_eq_zero_of_valuation_lt_one, hσ]

theorem differentiable_germ_cons (l : EquivariantRadialContraction) {F : BoundaryClosedFlags Y 1} (hF : F.radial_contraction_condition) {N : ℕ}
    {G : (Fin (N + 1) → Y) → ℂ} (hG : (exists_joint_modular_model F (N + 1)).DifferentiablePointGerm G) {z : Y} (hz : z ∈ F.Ω) :
    (exists_joint_modular_model F N).DifferentiablePointGerm fun y' => G (Fin.cons z y') := by
  intro O σ h
  obtain ⟨h_loc_21430, τ, h₀, h_loc_11990, hτ, -⟩ := exists_chart_eventually_left_inverse l hF hz
  have hd := hG _ _ (modular_model_evaluation_condition h₀ h)
  let L : Space_1 N → Space_1 (N + 1) := fun ξ => Fin.cons (F.p z 0) ξ
  have hL : Differentiable ℂ L := by
    refine differentiable_pi.2 fun j => Fin.cases ?_ (fun k => ?_) j
    · simp [L]
    · simpa [L] using differentiable_apply (𝕜 := ℂ) (F' := fun _ : Fin N => ℂ) k
  refine (hd.comp hL.differentiableOn fun ξ hξ => ?_).congr fun ξ hξ => ?_
  · simp only [L, Set.mem_ofPred_eq, Fin.cons_zero, Fin.tail_cons, fin_one_const_eq]
    exact ⟨h_loc_11990, hξ⟩
  · simp [L, fin_one_const_eq, hτ]


theorem finite_model_fiber {F : BoundaryClosedFlags Y 1} (hF : F.radial_contraction_condition) (N : ℕ) (ξ : Space_1 N) :
    ((exists_joint_modular_model F N).exists_nearby_value_with_bounded_finset ξ).Finite := by
  refine (Set.Finite.pi (t := fun j => F.exists_nearby_value_with_bounded_finset (fun _ => ξ j)) fun j => hF.2.2.2 _).subset ?_
  intro y hy
  simp only [Set.mem_pi, Set.mem_univ, true_implies]
  intro j
  exact mem_constant_fiber.2 (modular_fiber_iff.1 hy j)

theorem measurable_fiber_tsum_3 (l : EquivariantRadialContraction) {F : BoundaryClosedFlags Y 1} (hF : F.radial_contraction_condition) {f : Y → ℝ≥0∞}
    (hf : ContinuousOn f F.Ω) : Measurable fun ξ : Space_1 1 => ∑' x : F.exists_nearby_value_with_bounded_finset ξ, f x := by
  obtain ⟨⟨-, -, -, hμ⟩, -⟩ := l.mass 1 Y F hF
  let _ : MeasurableSpace F.Ω := borel F.Ω
  have _ : BorelSpace F.Ω := ⟨rfl⟩
  obtain ⟨μ, -, -, h⟩ := hμ
  exact (h f hf.domRestrict.measurable).1

theorem measurable_fiber_tsum_of_continuous_on (l : EquivariantRadialContraction) {F : BoundaryClosedFlags Y 1} (hF : F.radial_contraction_condition) (N : ℕ)
    {g : (Fin N → Y) → ℝ≥0∞} (hg : ContinuousOn g (exists_joint_modular_model F N).Ω) :
    Measurable fun ξ : Space_1 N => ∑' y : (exists_joint_modular_model F N).exists_nearby_value_with_bounded_finset ξ, g y := by
  classical
  obtain ⟨-, -, hconv, -⟩ := l.analytic_family_specialization_1 1 Y F hF
  set V : Set (Space_1 N) := {ξ | ∀ j, MvPolynomial.eval (fun _ => ξ j) F.Δ ≠ 0} with h_arg_13208
  have hD : IsOpen {η : Space_1 1 | MvPolynomial.eval η F.Δ ≠ 0} :=
    isOpen_ne_fun (MvPolynomial.continuous_eval F.Δ) continuous_const
  have hcj : ∀ j : Fin N, Continuous fun ξ : Space_1 N => (fun _ : Fin 1 => ξ j) :=
    fun j => continuous_pi fun _ => continuous_apply j
  have hV : IsOpen V := by
    have : V = ⋂ j, (fun ξ : Space_1 N => (fun _ : Fin 1 => ξ j)) ⁻¹'
        {η : Space_1 1 | MvPolynomial.eval η F.Δ ≠ 0} := by
      ext ξ; simp [h_arg_13208]
    rw [this]; exact isOpen_iInter_of_finite fun j => hD.preimage (hcj j)
  set Φ := fun ξ : Space_1 N => ∑' y : (exists_joint_modular_model F N).exists_nearby_value_with_bounded_finset ξ, g y
  have hoff : ∀ ξ ∉ V, Φ ξ = 0 := by
    intro ξ hξ
    simp only [h_arg_13208, Set.mem_ofPred_eq, not_forall, not_not] at hξ
    obtain ⟨j, hj⟩ := hξ
    refine ENNReal.tsum_eq_zero.2 fun y => absurd hj ?_
    have := modular_fiber_iff.1 y.2 j
    rw [← this.2, fin_one_const_eq]
    exact hF.2.1 _ this.1
  have hon : ContinuousOn Φ V := by
    refine continuousOn_of_locally_continuousOn fun ξ hξ => ?_
    have hr : ∀ j, ∃ r > 0, ball (fun _ : Fin 1 => ξ j) r ⊆
        {η : Space_1 1 | MvPolynomial.eval η F.Δ ≠ 0} :=
      fun j => Metric.isOpen_iff.1 hD _ (hξ j)
    choose r hr0 h_loc_7313 using hr
    have hs : ∀ j, ∃ σ : Fin F.finrank_adjoin_le_card_of_galois_labels → Space_1 1 → Y,
        (∀ i, F.evaluation_chart_condition (ball (fun _ => ξ j) (r j)) (σ i)) ∧
        ∀ η ∈ ball (fun _ : Fin 1 => ξ j) (r j), BijOn (fun i => σ i η) univ (F.exists_nearby_value_with_bounded_finset η) :=
      fun j => hconv _ isOpen_ball (convex_ball _ _) fun η hη => h_loc_7313 j hη
    choose σ hσ hbij using hs
    set t : Set (Space_1 N) := {η | ∀ j, (fun _ : Fin 1 => η j) ∈ ball (fun _ : Fin 1 => ξ j) (r j)}
      with h_arg_10601
    have ht : IsOpen t := by
      have : t = ⋂ j, (fun η : Space_1 N => (fun _ : Fin 1 => η j)) ⁻¹'
          ball (fun _ : Fin 1 => ξ j) (r j) := by
        ext η; simp [h_arg_10601]
      rw [this]; exact isOpen_iInter_of_finite fun j => isOpen_ball.preimage (hcj j)
    have h_mem_1357 : ξ ∈ t := fun j => mem_ball_self (hr0 j)
    refine ⟨t, ht, h_mem_1357, ?_⟩
    have heq : ∀ η ∈ t, Φ η = ∑ K : Fin N → Fin F.finrank_adjoin_le_card_of_galois_labels,
        g (fun j => σ j (K j) (fun _ => η j)) := by
      intro η hη
      have hmem : ∀ K : Fin N → Fin F.finrank_adjoin_le_card_of_galois_labels,
          (fun j => σ j (K j) (fun _ => η j)) ∈ (exists_joint_modular_model F N).exists_nearby_value_with_bounded_finset η := by
        intro K
        refine modular_fiber_iff.2 fun j => ?_
        exact mem_constant_fiber.1 ((hbij j _ (hη j)).mapsTo (Set.mem_univ (K j)))
      let e : (Fin N → Fin F.finrank_adjoin_le_card_of_galois_labels) → (exists_joint_modular_model F N).exists_nearby_value_with_bounded_finset η := fun K => ⟨_, hmem K⟩
      have he : Function.Bijective e := by
        constructor
        · intro K K' hK
          funext j
          exact (hbij j _ (hη j)).injOn (Set.mem_univ _) (Set.mem_univ _)
            (congrFun (congrArg Subtype.val hK) j)
        · intro y
          have : ∀ j, ∃ k, σ j k (fun _ => η j) = y.1 j := by
            intro j
            obtain ⟨k, -, hk⟩ := (hbij j _ (hη j)).surjOn (mem_constant_fiber.2 (modular_fiber_iff.1 y.2 j))
            exact ⟨k, hk⟩
          choose K hK using this
          exact ⟨K, Subtype.ext (funext hK)⟩
      show ∑' y : (exists_joint_modular_model F N).exists_nearby_value_with_bounded_finset η, g y = _
      rw [← (Equiv.ofBijective e he).tsum_eq, tsum_fintype]
      rfl
    refine ContinuousOn.congr ?_ fun η hη => heq η hη.2
    refine (continuousOn_finsetSum _ fun K _ => ?_).mono Set.inter_subset_right
    refine hg.comp (continuousOn_pi.2 fun j => ?_) ?_
    · exact (hσ j (K j)).2.1.comp (hcj j).continuousOn (s := t) fun η hη => hη j
    · intro η hη j
      exact ((hσ j (K j)).2.2 _ (hη j)).1
  have : Φ = V.piecewise Φ 0 := by
    funext ξ
    by_cases h : ξ ∈ V
    · simp [Set.piecewise, h]
    · simp [Set.piecewise, h, hoff ξ h]
  show Measurable Φ
  rw [this]
  exact hon.measurable_piecewise continuousOn_const hV.measurableSet


theorem fiber_sum_fin_cons (F : BoundaryClosedFlags Y 1) (N : ℕ) (t : ℂ) (ξ : Space_1 N)
    (g : (Fin (N + 1) → Y) → ℝ≥0∞) :
    ∑' y : (exists_joint_modular_model F (N + 1)).exists_nearby_value_with_bounded_finset (Fin.cons t ξ), g y =
      ∑' y' : (exists_joint_modular_model F N).exists_nearby_value_with_bounded_finset ξ, ∑' frame_residual : F.exists_nearby_value_with_bounded_finset (fun _ => t), g (Fin.cons frame_residual y') := by
  let e : F.exists_nearby_value_with_bounded_finset (fun _ => t) × (exists_joint_modular_model F N).exists_nearby_value_with_bounded_finset ξ ≃ (exists_joint_modular_model F (N + 1)).exists_nearby_value_with_bounded_finset (Fin.cons t ξ) :=
    { toFun := fun p => ⟨Fin.cons p.1.1 p.2.1, modular_fiber_iff.2 fun j => Fin.cases
        (by simpa using mem_constant_fiber.1 p.1.2) (fun k => by simpa using modular_fiber_iff.1 p.2.2 k) j⟩
      invFun := fun y => (⟨y.1 0, mem_constant_fiber.2 (by simpa using modular_fiber_iff.1 y.2 0)⟩,
        ⟨Fin.tail y.1, modular_fiber_iff.2 fun k => by simpa [Fin.tail] using modular_fiber_iff.1 y.2 k.succ⟩)
      left_inv := fun p => by ext <;> simp
      right_inv := fun y => by ext1; simp }
  rw [← e.tsum_eq, ENNReal.tsum_prod', ENNReal.tsum_comm]
  rfl

theorem measurable_fiber_integral_sum (l : EquivariantRadialContraction) {F : BoundaryClosedFlags Y 1} (hF : F.radial_contraction_condition) (N : ℕ)
    {g : (Fin (N + 1) → Y) → ℝ≥0∞} (hg : ContinuousOn g (exists_joint_modular_model F (N + 1)).Ω) :
    Measurable (fun ξ : Space_1 N => ∑' y' : (exists_joint_modular_model F N).exists_nearby_value_with_bounded_finset ξ,
      F.paired_integrals_eq_diagonal fun frame_residual => g (Fin.cons frame_residual y')) ∧
    (exists_joint_modular_model F (N + 1)).paired_integrals_eq_diagonal g =
      ∫⁻ ξ, ∑' y' : (exists_joint_modular_model F N).exists_nearby_value_with_bounded_finset ξ, F.paired_integrals_eq_diagonal fun frame_residual => g (Fin.cons frame_residual y') := by
  have hΦ := measurable_fiber_tsum_of_continuous_on l hF (N + 1) hg
  set Φ := fun ξ : Space_1 (N + 1) => ∑' y : (exists_joint_modular_model F (N + 1)).exists_nearby_value_with_bounded_finset ξ, g y with h_arg_2180
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (N + 1) => ℂ) 0
  have hmp : MeasurePreserving e.symm ((volume : Measure ℂ).prod (volume : Measure (Space_1 N)))
      volume := (volume_preserving_piFinSuccAbove (fun _ : Fin (N + 1) => ℂ) 0).symm
  have he : ∀ t coordinate_values, e.symm (t, coordinate_values) = Fin.cons t coordinate_values := fun t coordinate_values => by
    simp [e, MeasurableEquiv.piFinSuccAbove_symm_apply]; rfl
  have hfu := volume_preserving_funUnique (Fin 1) ℂ
  have combine_arithmetic_bounds : ∀ coordinate_values, ∫⁻ t, Φ (e.symm (t, coordinate_values)) =
      ∑' y' : (exists_joint_modular_model F N).exists_nearby_value_with_bounded_finset coordinate_values, F.paired_integrals_eq_diagonal fun frame_residual => g (Fin.cons frame_residual y') := by
    intro coordinate_values
    have : Countable ((exists_joint_modular_model F N).exists_nearby_value_with_bounded_finset coordinate_values) := (finite_model_fiber hF N coordinate_values).countable.to_subtype
    simp_rw [he, h_arg_2180, fiber_sum_fin_cons]
    have hmeas : ∀ y' : (exists_joint_modular_model F N).exists_nearby_value_with_bounded_finset coordinate_values,
        Measurable fun ξ : Space_1 1 => ∑' frame_residual : F.exists_nearby_value_with_bounded_finset ξ, g (Fin.cons frame_residual y'.1) := by
      intro y'
      have hcons : Continuous fun frame_residual : Y => (Fin.cons frame_residual y'.1 : Fin (N + 1) → Y) :=
        continuous_pi fun j =>
          Fin.cases (by simpa using continuous_id') (fun k => by simpa using continuous_const) j
      exact measurable_fiber_tsum_3 l hF (f := fun frame_residual => g (Fin.cons frame_residual y'.1)) (hg.comp hcons.continuousOn
        fun frame_residual hy0 => show ∀ j, _ ∈ F.Ω from fun j =>
          Fin.cases (by simpa using hy0) (fun k => by simpa using (modular_fiber_iff.1 y'.2 k).1) j)
    have hc : Measurable fun t : ℂ => (fun _ : Fin 1 => t) :=
      (continuous_pi fun _ => continuous_id).measurable
    rw [lintegral_tsum (f := fun (y' : (exists_joint_modular_model F N).exists_nearby_value_with_bounded_finset coordinate_values) (t : ℂ) =>
      ∑' frame_residual : F.exists_nearby_value_with_bounded_finset (fun _ => t), g (Fin.cons frame_residual y'.1))
      fun y' => ((hmeas y').comp hc).aemeasurable]
    congr 1; funext y'
    unfold BoundaryClosedFlags.paired_integrals_eq_diagonal
    rw [← hfu.lintegral_comp_emb (MeasurableEquiv.funUnique (Fin 1) ℂ).measurableEmbedding]
    congr 1; funext ξ
    rw [show (fun _ : Fin 1 => (MeasurableEquiv.funUnique (Fin 1) ℂ) ξ) = ξ from constant_eq_zero_of_valuation_lt_one ξ]
  refine ⟨?_, ?_⟩
  · have := (hΦ.comp e.symm.measurable).lintegral_prod_left' (μ := (volume : Measure ℂ))
    simpa only [Function.comp_def, combine_arithmetic_bounds] using this
  · have h1 : (exists_joint_modular_model F (N + 1)).paired_integrals_eq_diagonal g = ∫⁻ ξ, Φ ξ := rfl
    rw [h1, ← hmp.lintegral_comp_emb e.symm.measurableEmbedding Φ,
      lintegral_prod_symm' (fun z => Φ (e.symm z)) (hΦ.comp e.symm.measurable)]
    congr 1; funext coordinate_values
    exact combine_arithmetic_bounds coordinate_values


theorem paired_integrals_zero (F : BoundaryClosedFlags Y 1) (f : (Fin 0 → Y) → ℝ≥0∞) :
    (exists_joint_modular_model F 0).paired_integrals_eq_diagonal f = f default := by
  have hs : ∀ ξ : Space_1 0, (exists_joint_modular_model F 0).exists_nearby_value_with_bounded_finset ξ = univ := fun ξ => by
    ext y; simp [modular_fiber_iff]
  unfold BoundaryClosedFlags.paired_integrals_eq_diagonal
  simp only [tsum_subtype, hs, Set.indicator_univ, tsum_fintype, Fintype.sum_unique]
  rw [lintegral_const]
  simp [volume_pi]

theorem paired_integrals_congr {X : Type} {n : ℕ} {U : BoundaryClosedFlags X n} {f f' : X → ℝ≥0∞}
    (h : ∀ x ∈ U.Ω, f x = f' x) : U.paired_integrals_eq_diagonal f = U.paired_integrals_eq_diagonal f' := by
  unfold BoundaryClosedFlags.paired_integrals_eq_diagonal
  congr 1; funext ξ; congr 1; funext x; exact h x.1 x.2.1

theorem of_real_eq_sum_enorm_sq {ι : Type} [Fintype ι] (c : ι → ℂ) :
    ENNReal.ofReal (exists_bounded_radical_certificate c) = ∑ i, ‖c i‖ₑ ^ 2 := by
  unfold exists_bounded_radical_certificate
  rw [ENNReal.ofReal_sum_of_nonneg fun i _ => by positivity]
  congr 1; funext i
  rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]

theorem real_identity_pairing_eq (c : Fin g → ℂ) :
    (star c ⬝ᵥ (1 : Matrix (Fin g) (Fin g) ℂ).mulVec c).re = exists_bounded_radical_certificate c := by
  rw [Matrix.one_mulVec]
  simp only [dotProduct, Pi.star_apply, Complex.re_sum, exists_bounded_radical_certificate]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Complex.star_def, Complex.conj_mul']
  norm_cast

theorem integral_enorm_sum_sq_eq_of_real {F : BoundaryClosedFlags Y 1} {h : Fin g → Y → ℂ} (hb : flag_matrix_condition F h 1) (c : Fin g → ℂ) :
    F.paired_integrals_eq_diagonal (fun y => ‖∑ i, c i * h i y‖ₑ ^ 2) = ENNReal.ofReal (exists_bounded_radical_certificate c) := by
  rw [hb.2.2.2 c, real_identity_pairing_eq]

theorem continuous_on_enorm_sq {X : Type} [TopologicalSpace X] {s : Set X} {f : X → ℂ} (hf : ContinuousOn f s) :
    ContinuousOn (fun x => ‖f x‖ₑ ^ 2) s :=
  (ENNReal.continuous_pow 2).comp_continuousOn hf.enorm

theorem continuous_on_sum_prod {F : BoundaryClosedFlags Y 1} {h : Fin g → Y → ℂ} (hh : ∀ i, ContinuousOn (h i) F.Ω)
    (N : ℕ) (d : (Fin N → Fin g) → ℂ) :
    ContinuousOn (fun y : Fin N → Y => ∑ I, d I * ∏ j, h (I j) (y j)) (exists_joint_modular_model F N).Ω :=
  continuousOn_finsetSum _ fun I _ => continuousOn_const.mul (continuousOn_finsetProd _ fun j _ =>
    (hh (I j)).comp (continuous_apply j).continuousOn fun _ hy => hy j)

theorem invariant_fiber_criterion {M : Type} [AddCommMonoid M] {N : ℕ} (f : (Fin (N + 1) → Fin g) → M) :
    ∑ I, f I = ∑ i, ∑ I' : Fin N → Fin g, f (Fin.cons i I') := by
  rw [← (Fin.consEquiv fun _ => Fin g).sum_comp, Fintype.sum_prod_type]; rfl

theorem exists_dual_tangent_expansion {N : ℕ} (h : Fin g → Y → ℂ) (d : (Fin (N + 1) → Fin g) → ℂ) (frame_residual : Y)
    (y' : Fin N → Y) :
    ∑ I, d I * ∏ j, h (I j) ((Fin.cons frame_residual y' : Fin (N + 1) → Y) j) =
      ∑ i, (∑ I' : Fin N → Fin g, d (Fin.cons i I') * ∏ j, h (I' j) (y' j)) * h i frame_residual := by
  rw [invariant_fiber_criterion]; refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun I' _ => ?_
  rw [Fin.prod_univ_succ]; simp only [Fin.cons_zero, Fin.cons_succ]; ring

theorem integral_norm_sq_tensor_sum (l : EquivariantRadialContraction) {F : BoundaryClosedFlags Y 1} (hF : F.radial_contraction_condition) {h : Fin g → Y → ℂ}
    (hb : flag_matrix_condition F h 1) : ∀ (N : ℕ) (d : (Fin N → Fin g) → ℂ),
    (exists_joint_modular_model F N).paired_integrals_eq_diagonal (fun y => ‖∑ I, d I * ∏ j, h (I j) (y j)‖ₑ ^ 2) = ENNReal.ofReal (exists_bounded_radical_certificate d)
  | 0, d => by
    rw [paired_integrals_zero, of_real_eq_sum_enorm_sq]
    simp
  | N + 1, d => by
    have hh : ∀ i, ContinuousOn (h i) F.Ω := fun i =>
      (l.analytic_family_specialization_1 1 Y F hF).2.2.2.2.2.1 (h i) (hb.2.1 i)
    rw [(measurable_fiber_integral_sum l hF N (continuous_on_enorm_sq (continuous_on_sum_prod hh (N + 1) d))).2]
    set c : Fin g → (Fin N → Y) → ℂ := fun i y' =>
      ∑ I' : Fin N → Fin g, d (Fin.cons i I') * ∏ j, h (I' j) (y' j) with h_arg_12545
    have combine_arithmetic_bounds : ∀ y' : Fin N → Y,
        F.paired_integrals_eq_diagonal (fun frame_residual => ‖∑ I, d I * ∏ j, h (I j) ((Fin.cons frame_residual y' : Fin (N + 1) → Y) j)‖ₑ ^ 2)
          = ∑ i, ‖c i y'‖ₑ ^ 2 := by
      intro y'
      simp only [exists_dual_tangent_expansion]
      rw [← of_real_eq_sum_enorm_sq, ← integral_enorm_sum_sq_eq_of_real hb]
    simp only [combine_arithmetic_bounds]
    have hswap : ∀ ξ : Space_1 N, ∑' y' : (exists_joint_modular_model F N).exists_nearby_value_with_bounded_finset ξ, ∑ i, ‖c i y'‖ₑ ^ 2 =
        ∑ i, ∑' y' : (exists_joint_modular_model F N).exists_nearby_value_with_bounded_finset ξ, ‖c i y'‖ₑ ^ 2 := fun ξ =>
      Summable.tsum_finsetSum fun _ _ => ENNReal.summable
    simp only [hswap]
    rw [lintegral_finsetSum _ fun i _ =>
      measurable_fiber_tsum_of_continuous_on l hF N (continuous_on_enorm_sq (continuous_on_sum_prod hh N fun I' => d (Fin.cons i I')))]
    have hi : ∀ i, ∫⁻ ξ, ∑' y' : (exists_joint_modular_model F N).exists_nearby_value_with_bounded_finset ξ, ‖c i y'‖ₑ ^ 2 =
        ENNReal.ofReal (exists_bounded_radical_certificate fun I' => d (Fin.cons i I')) := fun i =>
      integral_norm_sq_tensor_sum l hF hb N fun I' => d (Fin.cons i I')
    refine (Finset.sum_congr rfl fun i _ => hi i).trans ?_
    rw [← ENNReal.ofReal_sum_of_nonneg (f := fun i => exists_bounded_radical_certificate fun I' => d (Fin.cons i I'))
      fun i _ => by unfold exists_bounded_radical_certificate; positivity]
    congr 1
    unfold exists_bounded_radical_certificate
    rw [invariant_fiber_criterion]


theorem alg_100 {F : BoundaryClosedFlags Y 1} {h : Fin g → Y → ℂ} (hb : flag_matrix_condition F h 1) (c : Fin g → ℂ)
    (hc : ∀ y ∈ F.Ω, ∑ i, c i * h i y = 0) : c = 0 := by
  have h0 : F.paired_integrals_eq_diagonal (fun y => ‖∑ i, c i * h i y‖ₑ ^ 2) = 0 := by
    rw [paired_integrals_congr (f' := fun _ => 0) fun y hy => by simp [hc y hy]]
    simp [BoundaryClosedFlags.paired_integrals_eq_diagonal]
  rw [integral_enorm_sum_sq_eq_of_real hb, ENNReal.ofReal_eq_zero] at h0
  unfold exists_bounded_radical_certificate at h0
  have h1 := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => sq_nonneg ‖c i‖)).1
    (le_antisymm h0 (Finset.sum_nonneg fun i _ => sq_nonneg _))
  funext i
  simpa using h1 i (Finset.mem_univ i)

theorem poi_100 {F : BoundaryClosedFlags Y 1} {h : Fin g → Y → ℂ} (hb : flag_matrix_condition F h 1) :
    ∃ (k : ℕ) (z : Fin k → Y), (∀ m, z m ∈ F.Ω) ∧
      ∀ c : Fin g → ℂ, (∀ m, ∑ i, c i * h i (z m) = 0) → c = 0 := by
  classical
  let φ : F.Ω → (Fin g → ℂ) := fun y i => h i y
  obtain ⟨b, h_le_3715, hlo_136, hli⟩ := exists_linearIndependent ℂ (Set.range φ)
  have : Finite b := hli.finite
  obtain ⟨k, ⟨e⟩⟩ := Finite.exists_equiv_fin b
  have hy : ∀ m : Fin k, ∃ y : F.Ω, φ y = (e.symm m).1 := fun m => h_le_3715 (e.symm m).2
  choose y hy using hy
  refine ⟨k, fun m => (y m).1, fun m => (y m).2, fun c hc => alg_100 hb c fun x hx => ?_⟩
  have analytic_polynomial_condition_of_special_linear : ∀ v ∈ b, c ⬝ᵥ v = 0 := by
    intro v wed_100
    have h1 := hc (e ⟨v, wed_100⟩)
    have h2 := hy (e ⟨v, wed_100⟩)
    rw [Equiv.symm_apply_apply] at h2
    have h2' : φ (y (e ⟨v, wed_100⟩)) = v := h2
    rw [← h2']
    exact h1
  have commuting_matrix_polynomial_relation : ∀ v ∈ Submodule.span ℂ b, c ⬝ᵥ v = 0 := by
    intro v wed_100
    induction wed_100 using Submodule.span_induction with
    | mem x hx => exact analytic_polynomial_condition_of_special_linear x hx
    | zero => simp
    | add x y _ _ hx hy => rw [dotProduct_add, hx, hy, add_zero]
    | smul a x _ hx => rw [dotProduct_smul, hx, smul_zero]
  have hφ : φ ⟨x, hx⟩ ∈ Submodule.span ℂ b := by
    rw [hlo_136]; exact Submodule.subset_span ⟨⟨x, hx⟩, rfl⟩
  exact commuting_matrix_polynomial_relation _ hφ

theorem exists_tensor_expansion_of_integrable (l : EquivariantRadialContraction) {F : BoundaryClosedFlags Y 1} (hF : F.radial_contraction_condition) {h : Fin g → Y → ℂ}
    (hb : flag_matrix_condition F h 1) : ∀ (N : ℕ) (G : (Fin N → Y) → ℂ), (exists_joint_modular_model F N).DifferentiablePointGerm G →
    (exists_joint_modular_model F N).paired_integrals_eq_diagonal (fun y => ‖G y‖ₑ ^ 2) < ⊤ →
    ∃ d : (Fin N → Fin g) → ℂ, ∀ y ∈ (exists_joint_modular_model F N).Ω, G y = ∑ I, d I * ∏ j, h (I j) (y j)
  | 0, G, _, _ => ⟨fun _ => G default, fun y _ => by simp [Subsingleton.elim y default]⟩
  | N + 1, G, hG, hm => by
    classical
    obtain ⟨k, z, hz, hzi⟩ := poi_100 hb
    let E : (Fin g → ℂ) →ₗ[ℂ] (Fin k → ℂ) := Matrix.mulVecLin (Matrix.of fun m i => h i (z m))
    have h_loc_24243 : ∀ c m, E c m = ∑ i, c i * h i (z m) := fun c m => by
      simp [E, Matrix.mulVec, dotProduct, mul_comm]
    have hE : LinearMap.ker E = ⊥ := by
      rw [LinearMap.ker_eq_bot']
      intro c hc
      exact hzi c fun m => by rw [← h_loc_24243, hc]; rfl
    obtain ⟨L, hL⟩ := E.exists_leftInverse_of_injective hE
    let A : Fin g → Fin k → ℂ := fun i m => L (fun j => if m = j then 1 else 0) i
    have h_loc_14464 : ∀ w i, L w i = ∑ m, A i m * w m := by
      intro w i
      rw [LinearMap.pi_apply_eq_sum_univ L w]
      simp [A, Finset.sum_apply, mul_comm]
    let c : Fin g → (Fin N → Y) → ℂ := fun i y' => ∑ m, A i m * G (Fin.cons (z m) y')
    have extension_size_le : ∀ y', (fun i => c i y') = L (fun m => G (Fin.cons (z m) y')) :=
      fun y' => funext fun i => (h_loc_14464 _ i).symm
    have h_loc_15022 : ∀ i, (exists_joint_modular_model F N).DifferentiablePointGerm (c i) := fun i =>
      differentiable_germ_linear_combination_3 _ fun m => differentiable_point_germ_mul_1 (differentiable_point_germ_const _) (differentiable_germ_cons l hF hG (hz m))
    have hco_100 : ContinuousOn (fun y => ‖G y‖ₑ ^ 2) (exists_joint_modular_model F (N + 1)).Ω :=
      continuous_on_enorm_sq (continuous_on_of_differentiable_germ l hF hG)
    obtain ⟨hmeas, h_loc_17407⟩ := measurable_fiber_integral_sum l hF N hco_100
    rw [h_loc_17407] at hm
    have hae := ae_lt_top' hmeas.aemeasurable hm.ne
    have hlo_168 : ∀ y' : Fin N → Y, y' ∈ (exists_joint_modular_model F N).Ω →
        F.paired_integrals_eq_diagonal (fun frame_residual => ‖G (Fin.cons frame_residual y')‖ₑ ^ 2) < ⊤ →
        ∀ frame_residual ∈ F.Ω, G (Fin.cons frame_residual y') = ∑ i, c i y' * h i frame_residual := by
      intro y' hy' hfin
      let f : Y → ℂ := fun frame_residual => if frame_residual ∈ F.Ω then G (Fin.cons frame_residual y') else 0
      have hf : f ∈ F.exists_spanning_families_of_power_bound 0 := by
        refine ⟨fun O τ hτ => ?_, fun frame_residual hy0 => by simp [f, hy0], ?_⟩
        · refine (differentiable_germ_fin_cons l hF hG hy' O τ hτ).congr fun ξ hξ => ?_
          simp [f, (hτ.2.2 ξ hξ).1]
        · simp only [Pi.zero_apply, neg_zero, Real.exp_zero, ENNReal.ofReal_one, mul_one]
          refine lt_of_le_of_lt (le_of_eq ?_) hfin
          exact paired_integrals_congr fun x hx => by simp [f, hx]
      obtain ⟨c', hc'⟩ := hb.2.2.1 f hf
      have com_102 : (fun m => G (Fin.cons (z m) y')) = E c' := by
        funext m
        have := hc' (z m) (hz m)
        simp only [f, hz m, ite_true] at this
        rw [this, h_loc_24243]
      have hcc : (fun i => c i y') = c' := by
        rw [extension_size_le, com_102, ← LinearMap.comp_apply, hL, LinearMap.id_apply]
      intro frame_residual hy0
      have := hc' frame_residual hy0
      simp only [f, hy0, ite_true] at this
      rw [this]
      exact Finset.sum_congr rfl fun i _ => by rw [← congrFun hcc i]
    have szp_100 : ∀ y' ∈ (exists_joint_modular_model F N).Ω, ∀ frame_residual ∈ F.Ω, G (Fin.cons frame_residual y') = ∑ i, c i y' * h i frame_residual := by
      intro y' hy' frame_residual hy0
      let D : (Fin N → Y) → ℂ := fun y' => G (Fin.cons frame_residual y') - ∑ i, c i y' * h i frame_residual
      have hD : (exists_joint_modular_model F N).DifferentiablePointGerm D :=
        differentiable_point_germ_sub (differentiable_germ_cons l hF hG hy0) (differentiable_germ_linear_combination_3 _ fun i => differentiable_point_germ_mul_1 (h_loc_15022 i) (differentiable_point_germ_const _))
      obtain ⟨O, σ, hs, hO, hσ, -⟩ := exists_local_inverse_section l hF N y' hy'
      have hcont : ContinuousOn (D ∘ σ) O := (hD O σ hs).continuousOn
      set S := {ξ : Space_1 N | ∑' y' : (exists_joint_modular_model F N).exists_nearby_value_with_bounded_finset ξ,
        F.paired_integrals_eq_diagonal (fun frame_residual => ‖G (Fin.cons frame_residual y')‖ₑ ^ 2) < ⊤} with h_loc_17124
      have house_zero_2 : ∀ ξ ∈ O ∩ S, (D ∘ σ) ξ = 0 := by
        rintro ξ ⟨h_mem_1303, hξ⟩
        have hmem : σ ξ ∈ (exists_joint_modular_model F N).exists_nearby_value_with_bounded_finset ξ := ⟨(hs.2.2 ξ h_mem_1303).1, (hs.2.2 ξ h_mem_1303).2⟩
        have hfin : F.paired_integrals_eq_diagonal (fun frame_residual => ‖G (Fin.cons frame_residual (σ ξ))‖ₑ ^ 2) < ⊤ :=
          lt_of_le_of_lt (ENNReal.le_tsum (f := fun y' : (exists_joint_modular_model F N).exists_nearby_value_with_bounded_finset ξ =>
            F.paired_integrals_eq_diagonal fun frame_residual => ‖G (Fin.cons frame_residual y'.1)‖ₑ ^ 2) ⟨σ ξ, hmem⟩) hξ
        simp [D, hlo_168 (σ ξ) (hs.2.2 ξ h_mem_1303).1 hfin frame_residual hy0]
      have h_loc_17519 : Dense S := Measure.dense_of_ae hae
      have nonvanishing_on_closed_ball_of_frequently : (exists_joint_modular_model F N).p y' ∈ closure (O ∩ S) := h_loc_17519.open_subset_closure_inter hs.1 hO
      have h1 := ((hcont _ hO).mono Set.inter_subset_left).mem_closure_image nonvanishing_on_closed_ball_of_frequently
      have h2 : (D ∘ σ) '' (O ∩ S) ⊆ {0} := by
        rintro _ ⟨ξ, hξ, rfl⟩; exact house_zero_2 ξ hξ
      have h3 := closure_mono h2 h1
      rw [closure_singleton, Set.mem_singleton_iff, Function.comp_apply, hσ] at h3
      exact sub_eq_zero.1 h3
    have commute_adjoin_of_commute_pow : ∀ i, (exists_joint_modular_model F N).paired_integrals_eq_diagonal (fun y' => ‖c i y'‖ₑ ^ 2) < ⊤ := by
      intro i
      refine lt_of_le_of_lt ?_ hm
      show ∫⁻ ξ, ∑' y' : (exists_joint_modular_model F N).exists_nearby_value_with_bounded_finset ξ, ‖c i y'‖ₑ ^ 2 ≤ _
      refine lintegral_mono fun ξ => ENNReal.tsum_le_tsum fun y' => ?_
      have hy' : y'.1 ∈ (exists_joint_modular_model F N).Ω := fun j => (modular_fiber_iff.1 y'.2 j).1
      rw [paired_integrals_congr (f' := fun frame_residual => ‖∑ i, c i y'.1 * h i frame_residual‖ₑ ^ 2)
        fun frame_residual hy0 => by rw [szp_100 _ hy' _ hy0], integral_enorm_sum_sq_eq_of_real hb, of_real_eq_sum_enorm_sq]
      exact Finset.single_le_sum (f := fun i => ‖c i y'.1‖ₑ ^ 2) (fun _ _ => bot_le)
        (Finset.mem_univ i)
    choose exists_continuous_polynomial_divided_difference h_diff_20 using fun i => exists_tensor_expansion_of_integrable l hF hb N (c i) (h_loc_15022 i) (commute_adjoin_of_commute_pow i)
    refine ⟨fun I => exists_continuous_polynomial_divided_difference (I 0) (Fin.tail I), fun y hy => ?_⟩
    have hy' : Fin.tail y ∈ (exists_joint_modular_model F N).Ω := fun j => hy j.succ
    rw [← Fin.cons_self_tail y, szp_100 _ hy' _ (hy 0), exists_dual_tangent_expansion]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [h_diff_20 i _ hy']
    simp

end linear_independence_of_height_conditions

theorem linear_independence_of_height_conditions : abs_valuation_compat_of_radial_contraction := by
  intro l g N Y _ F h hF hb
  exact ⟨linear_independence_of_height_conditions.integral_norm_sq_tensor_sum l hF hb N,
    fun G hG hm => linear_independence_of_height_conditions.exists_tensor_expansion_of_integrable l hF hb N G hG hm⟩

end w_arith.PolynomialLinearAlgebra_1.ConePolynomialSystem
