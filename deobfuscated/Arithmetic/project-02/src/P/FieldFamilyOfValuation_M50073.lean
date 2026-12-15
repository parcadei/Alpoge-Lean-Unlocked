import P.MapPowAndAevalOfMapMulRight_M03869
import P.IntegralZeroSetBounds_M73250

noncomputable section

namespace w_arith.ValuedFieldExtensions_5.discriminant_error_bound

open Module IntermediateFieldIndependence_2 IntermediateField
open scoped NNReal Classical Matrix

namespace field_family_of_valuation

variable {L Ω F : Type} [Field L] [Field Ω] [Field F] [Algebra L Ω] [Algebra Ω F]

omit [Algebra L Ω] in
theorem mem_polynomial_atlas_move (k : NormalLevelSubgroup) [IsCurveFunctionField Ω F] {S : FiniteFieldFamily L} (M : AnalyticLocalSection Ω F S) (j : SemilinearFieldEquiv Ω F F)
    {g : F} (hg : j.σ g = g) {β : S.monodromy_comparison_condition} (h : g ∈ M.Pol_101 β) : g ∈ (M.move j).Pol_101 β := by
  obtain ⟨h1, h2, h3⟩ := h
  have hs : j.σ.symm g = g := by rw [RingEquiv.symm_apply_eq]; exact hg.symm
  refine ⟨fun x hx => ?_, ?_, ?_⟩
  · have hx' : g ∈ (x.eventually_siegel_family_estimate j).R := (k.has_100.field_algebra_condition_4 Ω F _ g).mpr (h1 (x.eventually_siegel_family_estimate j) hx)
    change g ∈ x.R.comap j.σ.symm.toRingHom at hx'
    rw [ValuationSubring.mem_comap] at hx'
    refine (k.has_100.field_algebra_condition_4 Ω F x g).mp ?_
    have hs' : j.σ.symm.toRingHom g = g := hs
    rwa [hs'] at hx'
  · show M.v β.1 (j.σ g) ≤ 1
    rw [hg]; exact h2
  · show M.v (S.adj_100 β).1 (j.σ g) ≤ 1
    rw [hg]; exact h3

end field_family_of_valuation

theorem field_family_of_valuation : arithmetic_valuation_condition_1 := by
  intro k rational_box_approximation_of_orthonormal finite_discriminant_bound discriminant_sum_bound L Ω F _ _ _ _ _ _ t h X Φ
  obtain ⟨C, -⟩ := k.family L Ω F t h X
  obtain ⟨⟨C', -, -, hfix⟩, -⟩ := rational_box_approximation_of_orthonormal L Ω F t h C Φ
  obtain ⟨a, ha0, exists_chain_preimage⟩ := discriminant_sum_bound L Ω F t h X Φ
  obtain ⟨s, hs⟩ := (k.valuation_matrix_of_block_normal_form h).finite C'.N (fun b => b.1 a = 1) ⟨a, ha0, fun b hb => hb⟩
  have hfm : ∀ b : AbsoluteValueExtensionPoint L t, ∃ (S : FiniteFieldFamily L) (M : AnalyticLocalSection Ω F S), IntegralProjectiveFamily X b.1 M ∧ AuxiliarySizeBounds M Φ :=
    fun b => by
      obtain ⟨S, M, h1, h2, -⟩ := finite_discriminant_bound L Ω F t h X b Φ
      exact ⟨S, M, h1, h2⟩
  choose S₀ M₀ h_loc_3537 using hfm
  have mat_106 : ∀ (b : AbsoluteValueExtensionPoint L t) (i : (S₀ b).ι), Nonempty (Place_1 L ((S₀ b).K i)) := fun b i =>
    @Infinite.nonempty _ (k.has_100.algebraic_field_condition_1 L ((S₀ b).K i))
  let R₀ : ∀ b : AbsoluteValueExtensionPoint L t, Finset (S₀ b).monodromy_comparison_condition := fun b =>
    (S₀ b).filtration_data_of_injective_cast ∪ Finset.univ.image fun i => (⟨i, (mat_106 b i).some⟩ : (S₀ b).monodromy_comparison_condition)
  let Z : Finset (F → L) := s.biUnion fun b => (R₀ b).image fun β u => (M₀ b).ev β u
  have key : ∀ b : AbsoluteValueExtensionPoint L t, ∃ (S : FiniteFieldFamily L) (M : AnalyticLocalSection Ω F S), LocalSectionSlopeCondition b.1 M ∧ AuxiliarySizeBounds M Φ ∧
      (b.1 a = 1 → Subsingleton S.ι ∧ ∀ i, IntegralValuationPresentation b.1 (M.v i) X.x) ∧
      (Subsingleton S.ι ∨ ∃ R : Set S.monodromy_comparison_condition, (∀ i, ∃ β ∈ R, β.1 = i) ∧ (∀ β ∈ S.filtration_data_of_injective_cast, β ∈ R) ∧
        ∀ β ∈ R, ∃ ζ ∈ Z, ∀ u ∈ Φ, M.ev β u = ζ u) := by
    intro b
    by_cases hb : b.1 a = 1
    · obtain ⟨S, M, h1, h2, h3, h4⟩ := exists_chain_preimage b hb
      exact ⟨S, M, h1.pre, h2, fun _ => ⟨h3, fun i => (h4 _).mpr ⟨i, rfl⟩⟩, Or.inl h3⟩
    · obtain ⟨b', h_arg_11041, h_loc_19963⟩ := (hs b).resolve_left hb
      obtain ⟨γ, hγ⟩ := (k.valuation_matrix_of_block_normal_form h).conj C'.N b' b fun x hx => (h_loc_19963 x hx).symm
      let j : SemilinearFieldEquiv Ω F F := ⟨C'.ρ γ, γ.toRingEquiv, fun c => C'.map_aeval_eq_aeval_map_of_compatible γ c⟩
      have hL : ∀ c, j.τ (algebraMap L Ω c) = algebraMap L Ω c := fun c => by
        have hm : algebraMap L Ω c ∈ C'.N.1 :=
          C'.N.1.algebraMap_mem ⟨algebraMap L Ω c, IntermediateField.algebraMap_mem _ c⟩
        exact γ.commutes ⟨_, hm⟩
      have hpre := k.loc.move L Ω F t h X b' (S₀ b') (M₀ b') (h_loc_3537 b').1.pre F j hL
      have hb1 : b'.1.comap j.τ.toRingHom = b.1 :=
        Valuation.ext fun x => by rw [Valuation.comap_apply]; exact (hγ x).symm
      have h_mem_1234 : ∀ u ∈ Φ, j.σ u = u := fun u hu => hfix γ u hu
      refine ⟨S₀ b', (M₀ b').move j, hb1 ▸ hpre, fun u hu β => ?_, fun h' => absurd h' hb,
        Or.inr ⟨(R₀ b' : Set (S₀ b').monodromy_comparison_condition), fun i => ?_, fun β hβ => ?_, fun β hβ => ?_⟩⟩
      · rcases (h_loc_3537 b').2 u hu β with h1 | h1
        · exact Or.inl (field_family_of_valuation.mem_polynomial_atlas_move k _ j (h_mem_1234 u hu) h1)
        · exact Or.inr (field_family_of_valuation.mem_polynomial_atlas_move k _ j (by rw [map_inv₀, h_mem_1234 u hu]) h1)
      · exact ⟨⟨i, (mat_106 b' i).some⟩, Finset.mem_coe.mpr
          (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))), rfl⟩
      · exact Finset.mem_coe.mpr (Finset.mem_union_left _ hβ)
      · refine ⟨fun u => (M₀ b').ev β u, Finset.mem_biUnion.mpr
          ⟨b', h_arg_11041, Finset.mem_image.mpr ⟨β, Finset.mem_coe.mp hβ, rfl⟩⟩, fun u hu => ?_⟩
        show β.2.val ((M₀ b').red β.1 (j.σ u)) = _
        rw [h_mem_1234 u hu]
        rfl
  choose S M hM using key
  exact ⟨⟨S, M⟩, fun b => (hM b).1, fun b => (hM b).2.1, ⟨a, ha0, fun b hb => (hM b).2.2.1 hb⟩,
    ⟨Z, fun b => (hM b).2.2.2⟩⟩

end w_arith.ValuedFieldExtensions_5.discriminant_error_bound
