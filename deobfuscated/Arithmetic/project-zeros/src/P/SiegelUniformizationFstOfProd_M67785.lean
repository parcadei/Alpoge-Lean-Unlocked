module

public import P.SquareCornerBounds_M08298
public import P.LintegralLeOfExceptionalSet_M40380
public import P.InjectiveActionTransport_M63107
public import P.ProjectiveImageRelation_M29395
public import P.UniformizationCompBijective_M25946
public import P.WeightedProductEstimate_M97679

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ExtendedRiemannHypothesis_1

open com_125 Ari_102 Ari_102.PrimeLocalAnalysis MetricCone

variable {w : com_125.FlatUltrafilterModel}

namespace FiniteIndexData

section Basic

variable {Γ Δ : Type} [Fintype Γ] [Fintype Δ]

theorem h_arg_4525.siegel_uniformization_fst_of_prod_1 {A : characteristic_locus → Γ} {X : characteristic_locus → Δ} (h : siegel_uniformization_1 fun o => (A o, X o)) : siegel_uniformization_1 A :=
  siegel_uniformization_1.comp h (fst_satisfies_prime_condition (Γ := Γ) (Φ := Δ))

theorem h_arg_4525.uniformization_right {A : characteristic_locus → Γ} {X : characteristic_locus → Δ} (h : siegel_uniformization_1 fun o => (A o, X o)) : siegel_uniformization_1 X :=
  siegel_uniformization_1.comp h (snd_projection_condition (Φ := Γ) (Γ := Δ))

theorem h_arg_4525.uniformization_of_bijective_action {act : Γ → Δ → Γ} (hb : ∀ d, Function.Bijective fun a => act a d) {A : characteristic_locus → Γ}
    {X : characteristic_locus → Δ} (h : siegel_uniformization_1 fun o => (A o, X o)) : siegel_uniformization_1 fun o => (act (A o) (X o), X o) := by
  have hg : Function.Bijective fun p : Γ × Δ => (act p.1 p.2, p.2) := by
    constructor
    · rintro ⟨a, d⟩ ⟨a', d'⟩ he
      simp only [Prod.mk.injEq] at he
      obtain ⟨h1, rfl⟩ := he
      simp only [Prod.mk.injEq, and_true]
      exact (hb d).1 h1
    · rintro ⟨c, d⟩
      obtain ⟨a, ha⟩ := (hb d).2 c
      exact ⟨(a, d), by simp only at ha ⊢; rw [ha]⟩
  exact siegel_uniformization_1.comp h (uniform_fibers_of_equiv (Equiv.ofBijective _ hg))


theorem family_le_mono {act : Γ → Δ → Γ} {ξ : Inv_100 w Γ} {y : Inv_100 w Δ} {δ δ' : ℝ} (h : Le act ξ y δ) (hδ : δ ≤ δ') :
    Le act ξ y δ' := by
  exact ⟨h.1, fun A X h_le_5470 => (h.2 A X h_le_5470).trans hδ⟩

theorem action_bound_of_square_error {act : Γ → Δ → Γ} {ξ coordinate_values : Inv_100 w Γ} {y : Inv_100 w Δ} {δ e : ℝ} (h : Le act ξ y δ)
    (hn : SquareCornerBounds ξ coordinate_values e) : Le act coordinate_values y (δ + 2 * e) := by
  refine ⟨h.1, fun A X h_le_5470 => ?_⟩
  have hA := h_arg_4525.siegel_uniformization_fst_of_prod_1 h_le_5470
  have hA' := h_arg_4525.siegel_uniformization_fst_of_prod_1 (h_arg_4525.uniformization_of_bijective_action h.1 h_le_5470)
  have h1 := dist_translate_scaled_sum (coordinate_values.Y A) (y.Y X) (ξ.Y A) (y.Y X)
  have h2 := dist_translate_scaled_sum (ξ.Y fun o => act (A o) (X o)) (y.Y X) (coordinate_values.Y fun o => act (A o) (X o)) (y.Y X)
  have e1 := hn A hA
  have e2 := hn _ hA'
  rw [dist_self, add_zero] at h1 h2
  rw [dist_comm] at e1
  have h3 := h.2 A X h_le_5470
  calc _ ≤ dist (coordinate_values.Y A ⊞₂ y.Y X) (ξ.Y A ⊞₂ y.Y X) +
        dist (ξ.Y A ⊞₂ y.Y X) (coordinate_values.Y (fun o => act (A o) (X o)) ⊞₂ y.Y X) := dist_triangle _ _ _
    _ ≤ dist (coordinate_values.Y A ⊞₂ y.Y X) (ξ.Y A ⊞₂ y.Y X) + (dist (ξ.Y A ⊞₂ y.Y X)
        (ξ.Y (fun o => act (A o) (X o)) ⊞₂ y.Y X) + dist (ξ.Y (fun o => act (A o) (X o)) ⊞₂ y.Y X)
        (coordinate_values.Y (fun o => act (A o) (X o)) ⊞₂ y.Y X)) := by gcongr; exact dist_triangle _ _ _
    _ ≤ δ + 2 * e := by linarith

theorem le_of_square_corner_bounds {act : Γ → Δ → Γ} {ξ : Inv_100 w Γ} {y y' : Inv_100 w Δ} {δ e : ℝ} (h : Le act ξ y δ)
    (hn : SquareCornerBounds y y' e) : Le act ξ y' (δ + 2 * e) := by
  refine ⟨h.1, fun A X h_le_5470 => ?_⟩
  have hX := h_arg_4525.uniformization_right h_le_5470
  have e1 := hn X hX
  have h1 := dist_translate_scaled_sum (ξ.Y A) (y'.Y X) (ξ.Y A) (y.Y X)
  have h2 := dist_translate_scaled_sum (ξ.Y fun o => act (A o) (X o)) (y.Y X) (ξ.Y fun o => act (A o) (X o)) (y'.Y X)
  rw [dist_self, zero_add] at h1 h2
  have h3 := h.2 A X h_le_5470
  rw [dist_comm (y'.Y X)] at h1
  calc _ ≤ dist (ξ.Y A ⊞₂ y'.Y X) (ξ.Y A ⊞₂ y.Y X) +
        dist (ξ.Y A ⊞₂ y.Y X) (ξ.Y (fun o => act (A o) (X o)) ⊞₂ y'.Y X) := dist_triangle _ _ _
    _ ≤ dist (ξ.Y A ⊞₂ y'.Y X) (ξ.Y A ⊞₂ y.Y X) + (dist (ξ.Y A ⊞₂ y.Y X)
        (ξ.Y (fun o => act (A o) (X o)) ⊞₂ y.Y X) + dist (ξ.Y (fun o => act (A o) (X o)) ⊞₂ y.Y X)
        (ξ.Y (fun o => act (A o) (X o)) ⊞₂ y'.Y X)) := by gcongr; exact dist_triangle _ _ _
    _ ≤ δ + 2 * e := by linarith

theorem action_le_reindex {Δ' : Type} [Fintype Δ'] {act : Γ → Δ → Γ} {ξ : Inv_100 w Γ} {y : Inv_100 w Δ} {δ : ℝ}
    (h : Le act ξ y δ) {f : Δ' → Δ} (hf : padic_coefficient_condition f) : Le (fun a d => act a (f d)) ξ (exi_108 f hf y) δ := by
  refine ⟨fun d => h.1 (f d), fun A X h_le_5470 => ?_⟩
  obtain ⟨hA, hX, hi⟩ := uniform_pair_iff.1 h_le_5470
  have hX' : siegel_uniformization_1 fun o => f (X o) := siegel_uniformization_1.comp hX hf
  have hi' : Indep A fun o => f (X o) := hi.mono (fun _ _ h => h) (fun _ _ h => by simp only [h])
  have hU : siegel_uniformization_1 fun o => (A o, f (X o)) := uniform_pair_iff.2 ⟨hA, hX', hi'⟩
  exact h.2 A (fun o => f (X o)) hU

theorem family_le_reindex {Γ' : Type} [Fintype Γ'] {act : Γ → Δ → Γ} {ξ : Inv_100 w Γ} {y : Inv_100 w Δ} {δ : ℝ}
    (h : Le act ξ y δ) (e : Γ' ≃ Γ) :
    Le (fun a d => e.symm (act (e a) d)) (exi_108 e (uniform_fibers_of_equiv e) ξ) y δ := by
  refine ⟨fun d => (e.symm.bijective.comp (h.1 d)).comp e.bijective, fun A X h_le_5470 => ?_⟩
  have hU : siegel_uniformization_1 fun o => (e (A o), X o) := by
    have hg : Function.Bijective fun p : Γ' × Δ => (e p.1, p.2) :=
      (Equiv.prodCongr e (Equiv.refl Δ)).bijective
    exact siegel_uniformization_1.comp h_le_5470 (uniform_fibers_of_equiv (Equiv.ofBijective _ hg))
  have h3 := h.2 (fun o => e (A o)) X hU
  show dist (ξ.Y (fun o => e (A o)) ⊞₂ y.Y X)
    (ξ.Y (fun o => e (e.symm (act (e (A o)) (X o)))) ⊞₂ y.Y X) ≤ δ
  simp only [Equiv.apply_symm_apply]
  exact h3

theorem lintegral_le_of_exceptional_set {act : Γ → Δ → Γ} {ξ coordinate_values : Inv_100 w Γ} {y y' : Inv_100 w Δ} {δ δ' : ℝ} (h : Le act ξ y δ)
    (h' : Le act coordinate_values y' δ') : Le act (add ξ coordinate_values) (add y y') (δ + δ') := by
  exact FiniteIndexFibers.lintegral_le_of_exceptional_set h h'

theorem le_add_right_1 {act : Γ → Δ → Γ} {ξ : Inv_100 w Γ} {y : Inv_100 w Δ} {δ : ℝ} (h : Le act ξ y δ)
    (p : Inv_100 w Δ) : Le act ξ (add y p) δ := by
  exact FiniteIndexFibers.le_add_right_1 h p

theorem le_smul {act : Γ → Δ → Γ} {ξ : Inv_100 w Γ} {y : Inv_100 w Δ} {δ : ℝ} (h : Le act ξ y δ) (c : ℝ≥0) :
    Le act (ξ.smul c) (y.smul c) (c * δ) := by
  refine ⟨h.1, fun A X h_le_5470 => ?_⟩
  show dist (c • ξ.Y A ⊞₂ c • y.Y X) (c • ξ.Y (fun o => act (A o) (X o)) ⊞₂ c • y.Y X) ≤ c * δ
  rw [← smul_metric_cone_box, ← smul_metric_cone_box, MetricCone.dist_smul_smul]
  exact mul_le_mul_of_nonneg_left (h.2 A X h_le_5470) c.2

theorem injective_action_transport {Θ scale_eq_1 : Type} [Fintype Θ] [Fintype scale_eq_1] {act : Γ → Δ → Γ}
    (hact : ∀ d, Function.Bijective fun a => act a d) (ρ : ℝ≥0) (φ : Γ → Θ) (ψ : Δ → scale_eq_1)
    (b : scale_eq_1 → Θ → Θ) (hb : ∀ e, Function.Injective (b e)) (hφ : ∀ a d, φ (act a d) = b (ψ d) (φ a)) :
    Le act (square_corner_bounds_map ρ φ (exists_bounded_local_ideal_expansion : Inv_100 w Γ)) (square_corner_bounds_map ρ ψ (exists_bounded_local_ideal_expansion : Inv_100 w Δ)) 0 := by
  exact CountingMeasure.injective_action_transport hact ρ φ ψ b hb hφ

theorem le_comp_add {act act' : Γ → Δ → Γ} {ξ : Inv_100 w Γ} {y : Inv_100 w Δ} {δ δ' : ℝ} (h : Le act ξ y δ)
    (h' : Le act' ξ y δ') : Le (fun a d => act' (act a d) d) ξ y (δ + δ') := by
  refine ⟨fun d => ((h'.1 d).comp (h.1 d)), fun A X h_le_5470 => ?_⟩
  have h1 := h.2 A X h_le_5470
  have h2 := h'.2 (fun o => act (A o) (X o)) X (h_arg_4525.uniformization_of_bijective_action h.1 h_le_5470)
  exact (dist_triangle _ _ _).trans (by linarith)

theorem inverse_action_le {act act' : Γ → Δ → Γ} {ξ : Inv_100 w Γ} {y : Inv_100 w Δ} {δ : ℝ} (h : Le act ξ y δ)
    (h₁ : ∀ a d, act' (act a d) d = a) (h₂ : ∀ a d, act (act' a d) d = a) : Le act' ξ y δ := by
  have hb' : ∀ d, Function.Bijective fun a => act' a d := fun d =>
    ⟨fun a b hab => by
      have := congrArg (fun x => act x d) hab
      simpa only [h₂] using this,
     fun a => ⟨act a d, h₁ a d⟩⟩
  refine ⟨hb', fun A X h_le_5470 => ?_⟩
  have h3 := h.2 (fun o => act' (A o) (X o)) X (h_arg_4525.uniformization_of_bijective_action hb' h_le_5470)
  have e : (fun o => act (act' (A o) (X o)) (X o)) = A := funext fun o => h₂ (A o) (X o)
  rw [e, dist_comm] at h3
  exact h3

theorem projective_image_relation {act : Γ → Δ → Γ} {ξ : Inv_100 w Γ} {y : Inv_100 w Δ} {δ : ℝ} (h : Le act ξ y δ) (θ : ℝ≥0) :
    Le act (global_bound_of_projective_image θ ξ) (global_bound_of_projective_image θ y) δ := by
  exact FiniteMassLowerBound.projective_image_relation h θ

theorem invariant_product_action {Φ : Type} [Fintype Φ] [Nonempty Φ] {act : Γ × Φ → Δ → Γ × Φ} {h_loc_16278 : Γ → Δ → Γ}
    (h₀ : ∀ d, Function.Bijective fun a => h_loc_16278 a d) (hfst : ∀ p d, (act p d).1 = h_loc_16278 p.1 d)
    {ξ : Inv_100 w (Γ × Φ)} {y : Inv_100 w Δ} {δ : ℝ} (h : Le act ξ y δ) : Le h_loc_16278 (push ξ) y δ := by
  exact IndexEquivalences.invariant_product_action h₀ hfst h

theorem le_push_of_le {Φ : Type} [Fintype Φ] [Nonempty Φ] {act : Γ → Δ × Φ → Γ} {h_loc_16278 : Γ → Δ → Γ}
    (hsnd : ∀ a p, act a p = h_loc_16278 a p.1) {ξ : Inv_100 w Γ} {y : Inv_100 w (Δ × Φ)} {δ : ℝ} (h : Le act ξ y δ) :
    Le h_loc_16278 ξ (push y) δ := by
  exact IndexEquivalences.le_push_of_le hsnd h

theorem uniform_action_fst {Φ Ψ : Type} [Fintype Φ] [Fintype Ψ] [Nonempty Φ] [Nonempty Ψ] {act : Γ × Φ → Δ × Ψ → Γ × Φ}
    {h_loc_16278 : Γ → Δ → Γ} (h₀ : ∀ d, Function.Bijective fun a => h_loc_16278 a d)
    (hfst : ∀ p r, (act p r).1 = h_loc_16278 p.1 r.1) {ξ : Inv_100 w (Γ × Φ)} {y : Inv_100 w (Δ × Ψ)} {δ : ℝ}
    (h : Le act ξ y δ) : Le h_loc_16278 (push ξ) (push y) δ := by
  exact IndexEquivalences.uniform_action_fst h₀ hfst h

end Basic

section Pi

variable {σ : Type} [Fintype σ] [DecidableEq σ] {Γ Δ : σ → Type} [∀ α, Fintype (Γ α)]
  [∀ α, Fintype (Δ α)]

theorem weighted_product_estimate_1 {act : ∀ α, Γ α → Δ α → Γ α} {F : ∀ α, Inv_100 w (Γ α)} {G : ∀ α, Inv_100 w (Δ α)} {δ : σ → ℝ}
    (h : ∀ α, Le (act α) (F α) (G α) (δ α)) :
    Le (fun a d α => act α (a α) (d α)) (Inv_100.wei_100 F) (Inv_100.wei_100 G) (Real.sqrt (∑ α, δ α ^ 2)) := by
  exact IndexEventMeasure.weighted_product_estimate_1 h

end Pi

end FiniteIndexData

end ExtendedRiemannHypothesis_1
