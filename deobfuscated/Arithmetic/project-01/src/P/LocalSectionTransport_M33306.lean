import P.BoundedLatticePairsOfMem_M20449

set_option autoImplicit false

noncomputable section

open Filter Topology

namespace ProjectiveVarieties_1.centralizes_rational_vector

namespace PolynomialLimits
variable {n : ℕ} {Z₀ Z Y₀ Y : CompactChartedSpace n}

def up (Φ : Z₀.M ≃ₜ Z.M) (Ψ : Y₀.M ≃ₜ Y.M) (h_loc_21981 : AnalyticLocalSection n Y₀.M) (c₀ : AnalyticLocalSection n Z₀.M) (c : AnalyticLocalSection n Z.M) : AnalyticLocalSection n Y.M :=
  Ψ.symm.toOpenPartialHomeomorph.trans (h_loc_21981.trans (c₀.symm.trans (Φ.toOpenPartialHomeomorph.trans c)))

theorem transported_chart_apply (Φ : Z₀.M ≃ₜ Z.M) (Ψ : Y₀.M ≃ₜ Y.M) (h_loc_21981 : AnalyticLocalSection n Y₀.M) (c₀ : AnalyticLocalSection n Z₀.M) (c : AnalyticLocalSection n Z.M) (y : Y.M) :
    up Φ Ψ h_loc_21981 c₀ c y = c (Φ (c₀.symm (h_loc_21981 (Ψ.symm y)))) := rfl

theorem mem_transition_source_iff (Φ : Z₀.M ≃ₜ Z.M) (Ψ : Y₀.M ≃ₜ Y.M) (h_loc_21981 : AnalyticLocalSection n Y₀.M) (c₀ : AnalyticLocalSection n Z₀.M) (c : AnalyticLocalSection n Z.M) (y : Y.M) :
    y ∈ (up Φ Ψ h_loc_21981 c₀ c).source ↔ Ψ.symm y ∈ h_loc_21981.source ∧ h_loc_21981 (Ψ.symm y) ∈ c₀.target ∧
      Φ (c₀.symm (h_loc_21981 (Ψ.symm y))) ∈ c.source :=
  ⟨fun h => ⟨h.2.1, h.2.2.1, h.2.2.2.2⟩, fun h => ⟨trivial, h.1, h.2.1, trivial, h.2.2⟩⟩

theorem local_section_transport {Φ : Z₀.M ≃ₜ Z.M} {Ψ : Y₀.M ≃ₜ Y.M} {h_loc_21981 : AnalyticLocalSection n Y₀.M} {c₀ : AnalyticLocalSection n Z₀.M} (c : AnalyticLocalSection n Z.M)
    {π₀ : Y₀.M → Z₀.M} {π : Y.M → Z.M} (h₀ : bounded_lattice_pairs_of_mem π₀ h_loc_21981 c₀) (h : ∀ y, π (Ψ y) = Φ (π₀ y)) : bounded_lattice_pairs_of_mem π (up Φ Ψ h_loc_21981 c₀ c) c := by
  intro y hy
  obtain ⟨h1, -, h3⟩ := (mem_transition_source_iff Φ Ψ h_loc_21981 c₀ c y).1 hy
  have e : Φ (c₀.symm (h_loc_21981 (Ψ.symm y))) = π y := by
    rw [(h₀ _ h1).2, c₀.left_inv (h₀ _ h1).1, ← h, Ψ.apply_symm_apply]
  rw [transported_chart_apply, e]
  exact ⟨e ▸ h3, rfl⟩

end PolynomialLimits

theorem polynomial_continuity_of_differential_hypotheses : DifferentialHypotheses → padic_subfield_polynomial_continuity → residue_basis_lifts_under_chart_pullback → realization_condition_1 := by
  intro _ twm_100 invariant_period_coefficient n Z₀ B _ _ _ O Z Φ μ hm
  refine ⟨fun O' h h_loc_12522 => ⟨h_loc_12522, fun x s hs => ?_, fun t => hm.cls _, fun _ h_mem_2487 => absurd h_mem_2487 (Set.notMem_empty _)⟩, ?_⟩
  · obtain ⟨D, c₀, c, φ, L, hx, hD⟩ := hm.loc x s (h hs)
    obtain ⟨γ, hγ, hγ'⟩ := L.metric
    exact ⟨D ∩ Prod.snd ⁻¹' O', c₀, fun t => c ⟨t.1, h t.2⟩, φ,
      ⟨L.isOpen.inter (h_loc_12522.preimage continuous_snd), fun q hq => ⟨(L.sub hq.1).1, hq.2⟩, L.differential_at_center, fun t => L.integral_of_derivation_valuation_bounds _,
        L.smooth.mono Set.inter_subset_left, fun q hq => L.holo q hq.1, fun q hq => L.det q hq.1,
        fun t y hq => L.eq ⟨t.1, h t.2⟩ y hq.1,
        ⟨γ, hγ.mono Set.inter_subset_left, fun t y hq => hγ' ⟨t.1, h t.2⟩ y hq.1⟩,
        fun t y v hq => L.has_deriv_at_matrix_subst ⟨t.1, h t.2⟩ y v hq.1, fun _ h_mem_2487 => absurd h_mem_2487 (Set.notMem_empty _)⟩, hx, hD, hs⟩
  intro a Γ₀ Y₀ π₀ Ω₀ Γ Y π Ω Ψ h_arg_2435 local_orbit_comparison hΨ
  refine ⟨hm.isOpen, fun y₀ s hs => ?_,
    fun t => (invariant_period_coefficient n a (Z t) (Γ t) (Y t) (π t) (Ω t) (local_orbit_comparison t t.2) Z₀ Γ₀ Y₀ π₀ Ω₀ (Φ t) (Ψ t) h_arg_2435 (hΨ t)).2.1 (hm.cls t),
    fun _ h_mem_2487 => absurd h_mem_2487 (Set.notMem_empty _)⟩
  obtain ⟨D, c₀, c, φ, L, hx, hD⟩ := hm.loc (π₀ y₀) s hs
  obtain ⟨γ, hγ, hγ'⟩ := L.metric
  have l₀ := twm_100 n a Z₀ Γ₀ Y₀ π₀ Ω₀ h_arg_2435
  obtain ⟨h_loc_21981, hy₀, u₀⟩ := l₀.2.2.1 c₀ y₀ hx
  have l := fun t : O => (twm_100 n a (Z t) (Γ t) (Y t) (π t) (Ω t) (local_orbit_comparison t t.2)).2.2.2.1 _ _ (PolynomialLimits.local_section_transport (c t) u₀ (hΨ t))
  have eq : ∀ (t : O) y, (y, t.1) ∈ D ∩ Prod.fst ⁻¹' h_loc_21981.target →
      Ψ t (h_loc_21981.symm y) ∈ (PolynomialLimits.up (Φ t) (Ψ t) h_loc_21981 c₀ (c t)).source ∧
        PolynomialLimits.up (Φ t) (Ψ t) h_loc_21981 c₀ (c t) (Ψ t (h_loc_21981.symm y)) = φ (y, t) := by
    intro t y hq
    have hy : y ∈ h_loc_21981.target := hq.2
    rw [PolynomialLimits.mem_transition_source_iff, PolynomialLimits.transported_chart_apply, (Ψ t).symm_apply_apply, h_loc_21981.right_inv hy]
    exact ⟨⟨h_loc_21981.map_target hy, (L.sub hq.1).1, (L.eq t y hq.1).1⟩, (L.eq t y hq.1).2⟩
  have tg := fun (t : O) y (hq : (y, t.1) ∈ D ∩ Prod.fst ⁻¹' h_loc_21981.target) => (l t).2.1 (φ (y, t))
    ((eq t y hq).2 ▸ (PolynomialLimits.up (Φ t) (Ψ t) h_loc_21981 c₀ (c t)).map_source (eq t y hq).1)
  refine ⟨D ∩ Prod.fst ⁻¹' h_loc_21981.target, h_loc_21981, fun t => PolynomialLimits.up (Φ t) (Ψ t) h_loc_21981 c₀ (c t), φ,
    ⟨L.isOpen.inter (h_loc_21981.open_target.preimage continuous_fst), fun q hq => ⟨hq.2, (L.sub hq.1).2⟩,
      (l₀.2.2.2.1 _ _ u₀).1 L.differential_at_center, fun t => (l t).1 (L.integral_of_derivation_valuation_bounds t), L.smooth.mono Set.inter_subset_left,
      fun q hq => L.holo q hq.1, fun q hq => L.det q hq.1, eq, ⟨γ, hγ.mono Set.inter_subset_left, fun t y hq => ?_⟩,
      fun t y v hq => ?_, fun _ h_mem_2487 => absurd h_mem_2487 (Set.notMem_empty _)⟩, hy₀, (u₀ y₀ hy₀).2 ▸ hD, h_loc_21981.map_source hy₀⟩
  · obtain ⟨-, h1, h2, -⟩ := tg t y hq
    rw [← hγ' t y hq.1]
    unfold local_section_transform_3
    rw [h2, (local_orbit_comparison t t.2).g, h1]
  · obtain ⟨-, h1, h2, h3⟩ := tg t y hq
    obtain ⟨X, hX, hX'⟩ := L.has_deriv_at_matrix_subst t y v hq.1
    refine ⟨X, ?_, hX'⟩
    rw [hX]
    unfold local_linear_field
    rw [h2, h3, Function.comp_apply, h1]

end ProjectiveVarieties_1.centralizes_rational_vector
