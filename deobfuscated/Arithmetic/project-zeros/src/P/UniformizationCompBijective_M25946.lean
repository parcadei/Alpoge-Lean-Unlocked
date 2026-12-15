module
public import P.SquareCornerBounds_M08298

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ExtendedRiemannHypothesis_1.FiniteIndexData.IndexEquivalences

open com_125 Ari_102 Ari_102.PrimeLocalAnalysis MetricCone ExtendedRiemannHypothesis_1.FiniteIndexData

variable {w : com_125.FlatUltrafilterModel}

variable {Γ Δ : Type} [Fintype Γ] [Fintype Δ]


theorem uniformization_comp_bijective {Γ' Δ' : Type} [Fintype Γ'] [Fintype Δ'] {E : characteristic_locus → Γ'} (h : siegel_uniformization_1 E) {f : Γ' → Δ'}
    (hf : Function.Bijective f) : siegel_uniformization_1 (f ∘ E) :=
  h.comp (Ari_102.PrimeLocalAnalysis.uniform_fibers_of_equiv (Equiv.ofBijective f hf))

theorem exists_uniform_middle_coordinate (Φ : Type) [Fintype Φ] [Nonempty Φ] {A : characteristic_locus → Γ} {X : characteristic_locus → Δ}
    (h : siegel_uniformization_1 (exi_114 A X)) : ∃ U : characteristic_locus → Φ, siegel_uniformization_1 (exi_114 (exi_114 A U) X) := by
  obtain ⟨U, hU, hi⟩ := exists_independent_subset_rank_bound Φ h.1
  have h3 : siegel_uniformization_1 (exi_114 U (exi_114 A X)) := uniform_pair_iff.2 ⟨hU, h, hi⟩
  exact ⟨U, uniformization_comp_bijective h3 (f := fun x => ((x.2.1, x.1), x.2.2))
    (Function.bijective_iff_has_inverse.2 ⟨fun x => (x.1.2, x.1.1, x.2), fun _ => rfl, fun _ => rfl⟩)⟩

theorem exists_uniform_last_coordinate (Φ : Type) [Fintype Φ] [Nonempty Φ] {A : characteristic_locus → Γ} {X : characteristic_locus → Δ}
    (h : siegel_uniformization_1 (exi_114 A X)) : ∃ U : characteristic_locus → Φ, siegel_uniformization_1 (exi_114 A (exi_114 X U)) := by
  obtain ⟨U, hU, hi⟩ := exists_independent_subset_rank_bound Φ h.1
  have h3 : siegel_uniformization_1 (exi_114 U (exi_114 A X)) := uniform_pair_iff.2 ⟨hU, h, hi⟩
  exact ⟨U, uniformization_comp_bijective h3 (f := fun x => (x.2.1, x.2.2, x.1))
    (Function.bijective_iff_has_inverse.2 ⟨fun x => (x.2.2, x.1, x.2.1), fun _ => rfl, fun _ => rfl⟩)⟩

theorem action_pair_uniformization {Γ' : Type} [Fintype Γ'] {act : Γ' → Δ → Γ'}
    (hb : ∀ d, Function.Bijective fun a => act a d) {A : characteristic_locus → Γ'} {X : characteristic_locus → Δ} (h : siegel_uniformization_1 (exi_114 A X)) :
    siegel_uniformization_1 (exi_114 (fun o => act (A o) (X o)) X) := by
  refine uniformization_comp_bijective h (f := fun p : Γ' × Δ => (act p.1 p.2, p.2)) ⟨?_, ?_⟩
  · rintro ⟨a, d⟩ ⟨a', d'⟩ he
    simp only [Prod.mk.injEq] at he
    obtain ⟨h1, rfl⟩ := he
    rw [(hb d).1 h1]
  · rintro ⟨c, d⟩
    obtain ⟨a, ha⟩ := (hb d).2 c
    exact ⟨(a, d), by simp only at ha ⊢; rw [ha]⟩

omit [Fintype Γ] [Fintype Δ] in
theorem dist_filtration_map_le {Γ' : Type} (Z : characteristic_locus → Γ') (u u' : w.A.M.F) : dist (filtration_level_condition_bounded_filtration_map Z u) (filtration_level_condition_bounded_filtration_map Z u') ≤ dist u u' := by
  simpa [filtration_level_condition_bounded_filtration_map] using (Had_100.lipschitz_with_proj ((box_cone_and_is_closed_of_bounded_parameters Z).1.clo_100 (box_cone_and_is_closed_of_bounded_parameters Z).2)).dist_le_mul u u'

omit [Fintype Γ] [Fintype Δ] in
theorem filtration_map_pair {h_loc_16278 : Γ → Δ → Γ} (h₀ : ∀ d, Function.Bijective fun a => h_loc_16278 a d)
    (A : characteristic_locus → Γ) (X : characteristic_locus → Δ) (u : w.A.M.F) :
    filtration_level_condition_bounded_filtration_map (exi_114 X fun o => h_loc_16278 (A o) (X o)) u = filtration_level_condition_bounded_filtration_map (exi_114 X A) u := by
  refine filtration_map_eq_of_mutual_observability (fun o o' e => ?_) (fun o o' e => ?_) u
  · simp only [Prod.mk.injEq] at e ⊢
    exact ⟨e.1, by rw [e.1, e.2]⟩
  · simp only [Prod.mk.injEq] at e ⊢
    refine ⟨e.1, (h₀ (X o)).1 ?_⟩
    simp only
    rw [e.2, e.1]

theorem invariant_product_action {Φ : Type} [Fintype Φ] [Nonempty Φ] {act : Γ × Φ → Δ → Γ × Φ} {h_loc_16278 : Γ → Δ → Γ}
    (h₀ : ∀ d, Function.Bijective fun a => h_loc_16278 a d) (hfst : ∀ p d, (act p d).1 = h_loc_16278 p.1 d)
    {ξ : Inv_100 w (Γ × Φ)} {y : Inv_100 w Δ} {δ : ℝ} (h : Le act ξ y δ) : Le h_loc_16278 (push ξ) y δ := by
  refine ⟨h₀, fun A X h_le_5470 => ?_⟩
  obtain ⟨U, hU⟩ := exists_uniform_middle_coordinate Φ h_le_5470
  obtain ⟨hAU, hX, hi⟩ := uniform_pair_iff.1 hU
  have h_loc_7251 : (fun o => act (exi_114 A U o) (X o)) =
      exi_114 (fun o => h_loc_16278 (A o) (X o)) (fun o => (act (A o, U o) (X o)).2) :=
    funext fun o => Prod.ext (hfst _ _) rfl
  have hU' := action_pair_uniformization h.1 hU
  rw [h_loc_7251] at hU'
  obtain ⟨h_arg_9077, -, hi'⟩ := uniform_pair_iff.1 hU'
  have hd := h.2 (exi_114 A U) X hU
  rw [h_loc_7251] at hd
  have measure_element : mem_polar_cone_1 (y.Y X) := mem_polar_cone_of_eq_zero w.A.prod (y.mean X hX)
  have p1 := filtration_map_independent_sum hi.symm (fun _ _ e => congrArg Prod.fst e) measure_element (y.fix X hX) (ξ.fix _ hAU)
  have p2 := filtration_map_independent_sum hi'.symm (fun _ _ e => congrArg Prod.fst e) measure_element (y.fix X hX) (ξ.fix _ h_arg_9077)
  rw [filtration_map_pair h₀] at p2
  rw [push_family_apply_1 ξ A U hAU, push_family_apply_1 ξ _ _ h_arg_9077, binary_sum_comm _ (y.Y X), binary_sum_comm _ (y.Y X), ← p1, ← p2]
  refine (dist_filtration_map_le _ _ _).trans ?_
  rw [binary_sum_comm (y.Y X), binary_sum_comm (y.Y X)]
  exact hd

theorem le_push_of_le {Φ : Type} [Fintype Φ] [Nonempty Φ] {act : Γ → Δ × Φ → Γ} {h_loc_16278 : Γ → Δ → Γ}
    (hsnd : ∀ a p, act a p = h_loc_16278 a p.1) {ξ : Inv_100 w Γ} {y : Inv_100 w (Δ × Φ)} {δ : ℝ} (h : Le act ξ y δ) :
    Le h_loc_16278 ξ (push y) δ := by
  have h₀ : ∀ d, Function.Bijective fun a => h_loc_16278 a d := fun d => by
    obtain ⟨φ⟩ := ‹Nonempty Φ›
    simpa only [hsnd] using h.1 (d, φ)
  refine ⟨h₀, fun A X h_le_5470 => ?_⟩
  obtain ⟨U, hU⟩ := exists_uniform_last_coordinate Φ h_le_5470
  obtain ⟨hA, h_le_5808, hi⟩ := uniform_pair_iff.1 hU
  have hact : (fun o => act (A o) (exi_114 X U o)) = fun o => h_loc_16278 (A o) (X o) :=
    funext fun o => hsnd _ _
  have hU' := action_pair_uniformization h.1 hU
  rw [hact] at hU'
  obtain ⟨hA', -, hi'⟩ := uniform_pair_iff.1 hU'
  have hd := h.2 A (exi_114 X U) hU
  rw [hact] at hd
  have p1 := filtration_map_independent_sum hi (fun _ _ e => congrArg Prod.fst e) (mem_polar_cone_of_eq_zero w.A.prod (ξ.mean A hA)) (ξ.fix A hA)
    (y.fix _ h_le_5808)
  have p2 := filtration_map_independent_sum hi' (fun _ _ e => congrArg Prod.fst e) (mem_polar_cone_of_eq_zero w.A.prod (ξ.mean _ hA'))
    (ξ.fix _ hA') (y.fix _ h_le_5808)
  have e : ∀ u : w.A.M.F, filtration_level_condition_bounded_filtration_map (exi_114 (fun o => h_loc_16278 (A o) (X o)) X) u = filtration_level_condition_bounded_filtration_map (exi_114 A X) u := by
    intro u
    rw [filtration_map_eq_of_mutual_observability (Z' := exi_114 X fun o => h_loc_16278 (A o) (X o)) (fun _ _ e => by
        simp only [Prod.mk.injEq] at e ⊢; exact ⟨e.2, e.1⟩) (fun _ _ e => by
        simp only [Prod.mk.injEq] at e ⊢; exact ⟨e.2, e.1⟩), filtration_map_pair h₀,
      filtration_map_eq_of_mutual_observability (Z := exi_114 X A) (Z' := exi_114 A X) (fun _ _ e => by
        simp only [Prod.mk.injEq] at e ⊢; exact ⟨e.2, e.1⟩) (fun _ _ e => by
        simp only [Prod.mk.injEq] at e ⊢; exact ⟨e.2, e.1⟩)]
  rw [e] at p2
  rw [push_family_apply_1 y X U h_le_5808, ← p1, ← p2]
  exact (dist_filtration_map_le _ _ _).trans hd

theorem uniform_action_fst {Φ Ψ : Type} [Fintype Φ] [Fintype Ψ] [Nonempty Φ] [Nonempty Ψ] {act : Γ × Φ → Δ × Ψ → Γ × Φ}
    {h_loc_16278 : Γ → Δ → Γ} (h₀ : ∀ d, Function.Bijective fun a => h_loc_16278 a d)
    (hfst : ∀ p r, (act p r).1 = h_loc_16278 p.1 r.1) {ξ : Inv_100 w (Γ × Φ)} {y : Inv_100 w (Δ × Ψ)} {δ : ℝ}
    (h : Le act ξ y δ) : Le h_loc_16278 (push ξ) (push y) δ :=
  le_push_of_le (act := fun a r => h_loc_16278 a r.1) (fun _ _ => rfl)
    (invariant_product_action (h_loc_16278 := fun a r => h_loc_16278 a r.1) (fun r => h₀ r.1) hfst h)

end ExtendedRiemannHypothesis_1.FiniteIndexData.IndexEquivalences
