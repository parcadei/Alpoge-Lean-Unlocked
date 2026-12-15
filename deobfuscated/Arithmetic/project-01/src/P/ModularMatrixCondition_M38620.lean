module
public import P.LiftOfValuationAndNonresonance_M38405
public import P.PresentationSupportRestriction_M72365

@[expose] public section

noncomputable section
namespace w_arith.AbelianHeights_1.Dual
open Filter

theorem modular_matrix_condition_21 : core_condition_psi := by
  intro hG _ hL hN hV _ g M hM τ he hτ E _ _ x hx Θ hΘ
  obtain ⟨_, gen⟩ := hN g M hM τ he hτ E x hx
  have V := hV g M hM τ he hτ E x hx
  have first_period_eq : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hM.ne'
  obtain ⟨c, hc⟩ : ∃ c : ℂ, c = (M : ℂ) ^ 2 := ⟨_, rfl⟩
  have hc0 : c ≠ 0 := hc ▸ pow_ne_zero _ first_period_eq
  have hs : Tendsto (fun z : Unit → Fin g → ℂ => c • z) (residual _) (residual _) :=
    tendsto_residual_of_isOpenMap (continuous_const_smul c) (isOpenMap_smul₀ hc0)
  obtain ⟨z, ⟨ev, exi_115, -⟩, eval_sum_eq_zero_map, h_loc_15145, -⟩ :=
    (dense_of_mem_residual ((gen Unit).and (hs.eventually (gen Unit)))).nonempty
  replace exi_115 : BoundedPowerSeriesSum τ x (z ()) (ev ()) := exi_115 ()
  replace h_loc_15145 : BoundedPowerSeriesSum τ x (c • z ()) (eval_sum_eq_zero_map ()) := h_loc_15145 ()
  have h_loc_12946 : ∀ {w : Fin g → ℂ}, FlatGradedFrame τ M w → FlatGradedFrame τ M (c • w) := by
    rintro w ⟨n, rfl⟩
    refine ⟨fun j => (M : ℤ) ^ 2 * n j, ?_⟩
    rw [eve_101, eve_101, ← Matrix.mulVec_smul]
    congr 1
    ext j
    simp [hc]
    ring
  obtain ⟨T, hT⟩ : ∃ T : (Unit → Fin g → ℂ) →ₗ[ℂ] (Fin g → ℂ), ∀ y, T y = c • y () :=
    ⟨{ toFun := fun y => c • y ()
       map_add' := fun y y' => smul_add _ _ _
       map_smul' := fun a y => by
         simp only [Pi.smul_apply, RingHom.id_apply]
         exact smul_comm _ _ _ }, fun _ => rfl⟩
  have hper : ∀ y : Unit → Fin g → ℂ, (∀ j, FlatGradedFrame τ M (y j)) → FlatGradedFrame τ M (T y) := fun y hy => by
    rw [hT]
    exact h_loc_12946 (hy ())
  have scale : ∀ {σ : ℂ ≃ₐ[base_field] ℂ} {w w' : Fin g → ℂ}, TranslatedFrame τ M σ w w' → TranslatedFrame τ M σ (c • w) (c • w') := by
    intro σ w w' hm
    have key := hL g M hM τ he hτ g M τ Unit T hM he hτ hper σ (fun _ => w) (fun _ => w') fun _ => hm
    rwa [hT, hT] at key
  have hrange : ∀ y, eval_sum_eq_zero_map () y ∈ Set.range (ev ()) := fun y =>
    ((V _ _ exi_115).2.2.2 _).2 fun σ hm => by
      have h1 := ((V _ _ h_loc_15145).2.1 σ _).1 (scale hm)
      have h2 := (V _ _ h_loc_15145).1 _ h1
      exact congrArg (fun f : E →ₐ[base_field] ℂ => f y) h2
  obtain ⟨ν, hν⟩ := exists_alg_hom_lift_of_mem_range (ev ()) (eval_sum_eq_zero_map ()) hrange
  refine ⟨ν, fun a y => ?_⟩
  haveI : NeZero (M ^ 2) := ⟨pow_ne_zero _ hM.ne'⟩
  obtain ⟨n, rfl⟩ : ∃ n : Fin g ⊕ Fin g → ℤ, (fun j => (n j : ZMod (M ^ 2))) = a :=
    ⟨fun j => (a j).val, funext fun j => by simp⟩
  have hva := hΘ.value n (z ()) (ev ()) exi_115
  obtain ⟨σ, hσ⟩ := (hG E (ev ())).2 ((ev ()).comp (Θ.t fun j => (n j : ZMod (M ^ 2))))
  have h_loc_19962 : (σ : ℂ →ₐ[base_field] ℂ).comp (ev ()) = (ev ()).comp (Θ.t fun j => (n j : ZMod (M ^ 2))) :=
    AlgHom.ext hσ
  have hm : TranslatedFrame τ M σ (z ()) (z () + eve_101 τ fun j => n j / M) := by
    refine ((V _ _ exi_115).2.1 σ _).2 ?_
    rw [h_loc_19962]
    exact hva
  have h1 := ((V _ _ h_loc_15145).2.1 σ _).1 (scale hm)
  have h2 : BoundedPowerSeriesSum τ x (c • (z () + eve_101 τ fun j => n j / M)) (eval_sum_eq_zero_map ()) := by
    refine ((V _ _ h_loc_15145).2.2.1 _).2 ⟨fun j => -n j, ?_⟩
    have hsub : c • z () - c • (z () + eve_101 τ fun j => n j / M) = -(c • eve_101 τ fun j => n j / M) := by
      rw [smul_add]
      abel
    rw [hsub, eve_101, eve_101, ← Matrix.mulVec_smul, ← Matrix.mulVec_neg]
    congr 1
    ext j
    simp [hc]
    field_simp
  have h3 := (V _ _ h2).1 _ h1
  apply (ev ()).injective
  calc (ev ()) (Θ.t _ (ν y)) = σ (ev () (ν y)) := (hσ (ν y)).symm
    _ = σ (eval_sum_eq_zero_map () y) := by rw [hν]
    _ = eval_sum_eq_zero_map () y := congrArg (fun f : E →ₐ[base_field] ℂ => f y) h3
    _ = ev () (ν y) := (hν y).symm

end w_arith.AbelianHeights_1.Dual
