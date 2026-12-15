import P.Bounded_M98742
import P.EventuallyPlaneIntegralEstimate_M51342

noncomputable section

namespace w_arith.ValuedFieldExtensions_5.ValuedSubspaces

open Module IntermediateFieldIndependence_2 IntermediateField discriminant_error_bound
open scoped NNReal Classical Matrix

theorem matrix_transfer : abstract_core_condition := by
  intro k hA hC hP hY hH L Ω F _ _ _ _ _ _ t hb hg ρ r E η ξ hE y z n d hz hG hp
  have exi_136 := k.valuation_matrix_of_block_normal_form hb
  have := hb.infinite_of_trivial_reduction
  obtain ⟨b₀⟩ := k.exists_weighted_extension hb
  have hd := (hG b₀).1.adm
  obtain ⟨⟨analytic_at_of_local_condition, -⟩, hh⟩ := hH L Ω F t hb hg ρ r E η ξ hE
  obtain ⟨⟨s0, -⟩, ⟨symmetric_shear_conjugation, -⟩, hR⟩ := hh n d hd
  obtain ⟨⟨N₀, hN₀⟩, h_loc_8439⟩ := hz
  obtain ⟨N, j, hN, hj⟩ := hA L Ω F t hb hg ρ r E η ξ hE N₀
  choose lv hlv using hj.cont
  obtain ⟨N', h0, h1, h2, -⟩ := exists_projective_data_at_blowup_stage exi_136 (d.biUnion fun i => Finset.univ.image i.g.1 ∪ {i.g.2, i.s, i.φ}) lv N
    (d.biUnion fun i => insert i.c (Finset.univ.image i.e))
  have fix : ∀ γ : Ω ≃ₐ[N'.1] Ω, ∀ i ∈ d, ValuedLinearData.aeval_preserves_congruence (j (eventually_plane_integral_estimate h0 γ)) i = i := fun γ i hi => by
    have e1 : ∀ f ∈ Finset.univ.image i.g.1 ∪ {i.g.2, i.s, i.φ}, (j (eventually_plane_integral_estimate h0 γ)).σ f = f := fun f hf => by
      rw [hlv f _ 1 fun a ha => γ.commutes ⟨a, h1 f (Finset.mem_biUnion.2 ⟨i, hi, hf⟩) ha⟩, hj.one]
    have e2 : ∀ a ∈ insert i.c (Finset.univ.image i.e), (j (eventually_plane_integral_estimate h0 γ)).τ a = a := fun a ha => by
      rw [hj.base]
      exact γ.commutes ⟨a, h2 a (Finset.mem_biUnion.2 ⟨i, hi, ha⟩)⟩
    obtain ⟨⟨w, σ⟩, s, e, c, φ⟩ := i
    simp only [ValuedLinearData.aeval_preserves_congruence, ValuedLinearData.mk.injEq, Prod.mk.injEq]
    exact ⟨⟨funext fun m => e1 _ (by simp), e1 _ (by simp)⟩, e1 _ (by simp), funext fun m => e2 _ (by simp),
      e2 _ (by simp), e1 _ (by simp)⟩
  obtain ⟨s, hs⟩ := exi_136.finite N' _ (exi_136.both _ _ h_loc_8439 (hP L Ω F t hb hg ρ r E η ξ hE n d hd))
  choose z' μ 𝒱 hpr hc using fun b => (hG b).2
  have main : ∀ (ι : Type) [Fintype ι] (u : ι → F) (m : ℤ) (ζ : AbsoluteValueExtensionPoint L t → ℝ), u ≠ 0 → (∀ i, u i ∈ E.X.R m 0) →
      (∀ (γ : Ω ≃ₐ[N'.1] Ω) i, (j (eventually_plane_integral_estimate h0 γ)).σ (u i) = u i) → (∀ b, z b = 0 → ζ b = 0) →
      (∀ b b', AbsoluteValueExtensionPoint.SamePowerClasses N' b b' → ζ b = ζ b') → (∀ b, ∀ q ∈ E.X.R m 0, q ≠ 0 →
        (∀ V ∈ 𝒱 b, V.valuation q = Finset.univ.sup fun i => V.valuation (u i)) → sum_eq_zero_of_moments_eq_zero E.X (μ b) m q ≤ ζ b) →
      hol_101 L Ω u (subgroup_growth_condition L t E d m ζ) := by
    intro ι _ u m ζ u0 hu hfix h_loc_1633 h_loc_16452 hw
    obtain ⟨Z, int_109, hl⟩ := (hY L Ω F ι u).2 u0 (s.biUnion 𝒱) fun V hV => by
      obtain ⟨b, -, hV⟩ := Finset.mem_biUnion.1 hV
      exact over_of_trace_realization ((hc b).statement_proved_2 V hV)
    refine ⟨Z, int_109, fun l hl' b => ?_⟩
    obtain ⟨q0, hq⟩ := hl l hl'
    rcases hs b with ⟨e, -, -, -, h, -⟩ | ⟨b', hb', e⟩
    · exact ⟨0, h.depth, by simp [sum_eq_zero_of_moments_eq_zero, h_loc_1633 b e]⟩
    obtain ⟨γ, hm⟩ := exi_136.conj N' b b' e
    have hf := hj.fixed (eventually_plane_integral_estimate h0 γ)
    obtain ⟨μ', submodule_sets, p1, p2⟩ := hC L Ω F t hb hg ρ r E η ξ hE _ hf b b' n d _ _ _
      (fun a => by rw [hj.base, restrict_aut_apply, hm a]) (hc b')
    rw [Finset.image_congr (g := id) (fix γ), Finset.image_id] at p1
    have spe_100 : (j (eventually_plane_integral_estimate h0 γ)).σ (∑ i, algebraic_relation_of_cofinite_specializations Ω (l i) * u i) = ∑ i, algebraic_relation_of_cofinite_specializations Ω (l i) * u i := by
      simp only [map_sum, map_mul, hfix, algebraic_relation_of_cofinite_specializations, SemilinearFieldEquiv.comm, hf.const]
    refine ⟨μ', p1.depth, ?_⟩
    rw [← spe_100, p2 _ _ q0, h_loc_16452 b b' e]
    refine hw b' _ (Submodule.sum_mem _ fun i _ => ?_) q0 fun V hV => hq V (Finset.mem_biUnion.2 ⟨b', hb', hV⟩)
    rw [← Algebra.smul_def]
    exact Submodule.smul_mem _ _ (hu i)
  refine ⟨main _ _ _ z symmetric_shear_conjugation (fun i => (hR i.1 i.2).2) (fun γ i => congrArg (·.g.2) (fix γ i.1 i.2)) (fun _ => id)
    (fun b b' e => hN₀ b b' fun a ha => e a (h0 (hN ha))) fun b q hq q0 h => ?_,
    main _ _ _ 0 s0 (fun i => (hR i.1 i.2).1) (fun γ i => congrArg (·.s) (fix γ i.1 i.2)) (fun _ _ => rfl)
      (fun _ _ _ => rfl) fun b q hq q0 h => ?_,
    main _ _ _ 0 analytic_at_of_local_condition (fun i => ((hE.can b₀).1 i.1 i.2).1) (fun γ i => (hj.fixed _).l i.1 i.2) (fun _ _ => rfl)
      (fun _ _ _ => rfl) fun b q hq q0 h => ?_⟩
  · exact ((hc b).top q hq q0 fun V hV => (h V hV).trans (Finset.sup_attach d fun i => V.valuation i.g.2)).trans
      (hp b _ (hpr b))
  · exact (hc b).twist q hq q0 fun V hV => (h V hV).trans (Finset.sup_attach d fun i => V.valuation i.s)
  · exact (hc b).can q hq q0 fun V hV => (h V hV).trans (Finset.sup_attach E.l V.valuation)

end w_arith.ValuedFieldExtensions_5.ValuedSubspaces
