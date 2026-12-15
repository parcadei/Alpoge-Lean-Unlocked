import P.ModelLiftingPrinciples_M58238

noncomputable section

namespace w_arith.SmoothCurve_1.witt_homogeneous_certificate



namespace PolynomialReconstructionConditions
open AlgebraicGeometry CategoryTheory SchemeFamilyOverRationals TopologicalSpace

lemma noetherian_space_parameter (Φ : SchemeFamilyOverRationals) : NoetherianSpace Φ.T := by
  have : IsLocallyNoetherian Φ.T := LocallyOfFiniteType.isLocallyNoetherian Φ.b
  have : CompactSpace Φ.T := QuasiCompact.compactSpace_of_compactSpace Φ.b
  have : IsNoetherian Φ.T := {}
  infer_instance

lemma compact_space_total_space (Φ : SchemeFamilyOverRationals) : CompactSpace Φ.X := by
  have : CompactSpace Φ.T := QuasiCompact.compactSpace_of_compactSpace Φ.b
  exact QuasiCompact.compactSpace_of_compactSpace Φ.π

lemma mem_radical_span_of_basic_open_cover {X : Scheme.{0}} {U : X.Opens} (hU : IsAffineOpen U) (x : Γ(X, U))
    (s : Set Γ(X, U)) (h : ∀ z ∈ X.basicOpen x, ∃ b ∈ s, z ∈ X.basicOpen b) :
    x ∈ (Ideal.span s).radical := by
  rw [Ideal.radical_eq_sInf, Submodule.mem_sInf]
  rintro p ⟨hp, hpp⟩
  by_contra hx
  let q : Spec Γ(X, U) := (⟨p, hpp⟩ : PrimeSpectrum Γ(X, U))
  have hq : q ∈ hU.fromSpec ⁻¹ᵁ X.basicOpen x := by
    rw [hU.fromSpec_preimage_basicOpen]; exact hx
  obtain ⟨b, hb, hz⟩ := h _ hq
  have hq' : q ∈ hU.fromSpec ⁻¹ᵁ X.basicOpen b := hz
  rw [hU.fromSpec_preimage_basicOpen] at hq'
  exact hq' (hp (Ideal.subset_span hb))

lemma exists_compatible_model_of_section (hS : number_field_absolute_value_bound_3) (hC : valuation_absolute_value_condition_2) (Φ : SchemeFamilyOverRationals) (χ : Φ.AnalyticLocalSection) :
    ∃ P : Φ.CompatibleCoordinateModel, P.U = χ.U := by
  have : NoetherianSpace Φ.T := noetherian_space_parameter Φ
  have hft : Algebra.FiniteType χ.A χ.B := by
    obtain ⟨n, P, -⟩ := χ.delta_condition
    exact P.toGenerators.finiteType
  obtain ⟨n, u, hu, blo_104⟩ := hS _ _ χ.δ hft χ.nodal
  have hmem : ∀ b ∈ Ideal.span (Set.range χ.δ),
      ∃ c : Fin n → χ.B, ∑ l, c l * χ.δ (u l) = b := by
    intro b hb
    rw [← blo_104] at hb
    exact Ideal.mem_span_range_iff_exists_fun.mp hb
  choose γ hγ using fun l => hmem _ (hu l)
  let S : Set Φ.T := {τ | Φ.parameter_condition_1 τ}
  have hSo : IsOpen S := (hC Φ).2.1
  let G : Set χ.A := {a | (Φ.T.basicOpen (U := χ.V) a : Set Φ.T) ⊆ S ∧
    algebraMap χ.A χ.B a ∈ Ideal.span (Set.range χ.δ)}
  have hcov : S ∩ χ.V ⊆ ⋃ a ∈ G, (Φ.T.basicOpen (U := χ.V) a : Set Φ.T) := by
    rintro τ ⟨h_mem_1138, h_arg_9225⟩
    obtain ⟨f, hf, hτ⟩ :=
      χ.is_affine_open.exists_basicOpen_le (V := χ.V ⊓ ⟨S, hSo⟩) ⟨τ, h_arg_9225, h_mem_1138⟩ h_arg_9225
    have bracket_cartan_lowering : (Φ.T.basicOpen f : Set Φ.T) ⊆ S := fun t ht => (hf ht).2
    have h_loc_1568 : algebraMap χ.A χ.B f ∈ (Ideal.span (Set.range χ.δ)).radical := by
      apply mem_radical_span_of_basic_open_cover χ.affine
      intro z hz
      change z ∈ Φ.X.basicOpen (Φ.π.appLE χ.V χ.U χ.le f) at hz
      rw [Scheme.basicOpen_appLE] at hz
      obtain ⟨h_loc_11508, hzf⟩ := hz
      have eval2_smul_of_is_homogeneous : Φ.admissible_place z := bracket_cartan_lowering hzf z rfl
      obtain ⟨b, hb⟩ := ((hC Φ).2.2 χ z h_loc_11508).mp eval2_smul_of_is_homogeneous
      exact ⟨_, ⟨b, rfl⟩, hb⟩
    obtain ⟨k, hk⟩ := h_loc_1568
    refine Set.mem_biUnion (x := f ^ (k + 1)) ⟨?_, ?_⟩ ?_
    · rw [Scheme.basicOpen_pow _ _ k.succ_pos]; exact bracket_cartan_lowering
    · convert Ideal.mul_mem_right (algebraMap χ.A χ.B f) _ hk using 1
      exact (map_pow (algebraMap χ.A χ.B) f (k + 1)).trans (pow_succ _ _)
    · rw [Scheme.basicOpen_pow _ _ k.succ_pos]; exact hτ
  obtain ⟨g, h_le_7478, hgf, mem_bot_of_is_algebraic⟩ := (NoetherianSpace.isCompact (S ∩ χ.V)).elim_finite_subcover_image
    (fun a _ => (Φ.T.basicOpen (U := χ.V) a).isOpen) hcov
  have h_loc_11548 : ∀ a : χ.A, ∃ c : Fin n → χ.B,
      a ∈ G → ∑ l, c l * χ.δ (u l) = algebraMap χ.A χ.B a := by
    intro a
    by_cases ha : a ∈ G
    · obtain ⟨c, hc⟩ := hmem _ ha.2
      exact ⟨c, fun _ => hc⟩
    · exact ⟨0, fun h => (ha h).elim⟩
  choose h hh using h_loc_11548
  refine ⟨{
    toAnalyticLocalSection := χ
    n := n
    u := u
    γ := γ
    g := g
    h := h
    finite := hgf
    eq := fun l => (hγ l).symm
    eq' := fun a ha => (hh a (h_le_7478 ha)).symm
    smooth := ?_ }, rfl⟩
  intro τ hτ
  constructor
  · intro hs
    obtain ⟨a, ha, h_loc_878⟩ := Set.mem_iUnion₂.mp (mem_bot_of_is_algebraic ⟨hs, hτ⟩)
    exact ⟨a, ha, h_loc_878⟩
  · rintro ⟨a, ha, h_loc_878⟩
    exact (h_le_7478 ha).1 h_loc_878

end PolynomialReconstructionConditions

theorem polynomial_reconstruction_of_extension : descent_condition := by
  intro _ hS hC Φ
  have := PolynomialReconstructionConditions.compact_space_total_space Φ
  have hP : ∀ y : Φ.X, ∃ P : Φ.CompatibleCoordinateModel, y ∈ P.U := by
    intro y
    obtain ⟨χ, hy⟩ := Φ.exists_siegel_combination_matrix y
    obtain ⟨P, hP⟩ := PolynomialReconstructionConditions.exists_compatible_model_of_section hS hC Φ χ
    exact ⟨P, hP ▸ hy⟩
  choose P hP using hP
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover (fun y => ((P y).U : Set Φ.X))
    (fun y => (P y).U.isOpen) (fun y _ => Set.mem_iUnion.mpr ⟨y, hP y⟩)
  refine ⟨t.card, fun j => P (t.equivFin.symm j), eq_top_iff.mpr fun z _ => ?_⟩
  obtain ⟨i, hi, hz⟩ := Set.mem_iUnion₂.mp (ht (Set.mem_univ z))
  rw [TopologicalSpace.Opens.mem_iSup]
  exact ⟨t.equivFin ⟨i, hi⟩, by simpa using hz⟩

end w_arith.SmoothCurve_1.witt_homogeneous_certificate
