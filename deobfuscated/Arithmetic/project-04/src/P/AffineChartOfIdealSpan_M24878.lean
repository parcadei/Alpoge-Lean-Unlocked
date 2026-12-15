import P.ChartVanishingOfSpanGenerators_M15293

noncomputable section

open CategoryTheory AlgebraicGeometry

namespace w_arith.Hyperbolic_1.IdealLocus

variable {k K : Type} [Field k] [Field K] [Algebra k K] {X X' : Scheme.{0}}

theorem affine_chart_of_ideal_span {π : X' ⟶ X} {J : X.IdealSheafData} (hπ : SchemeGeometry_7.ideal_morphism_condition π J)
    {A A' : Subalgebra k K} (h_mem_503 : A ≤ A') {ι : Spec (CommRingCat.of A) ⟶ X} [IsOpenImmersion ι]
    {n : ℕ} {am : Fin n → A} (blo_104 : chart_vanishing_ideal_1 J ι = Ideal.span (Set.range am))
    (u : Fin n → K) (hu : ∀ m, u m ∈ A') (l : Fin n) (hua : ∀ m, u m * (am l : K) = am m)
    (hgen : ∀ y ∈ A', y ∈ Algebra.adjoin A (Set.range u)) (ha : am l ≠ 0)
    {ι' : Spec (CommRingCat.of A') ⟶ X'}
    (hι' : ι' ≫ π = Spec.map (CommRingCat.ofHom (Subalgebra.inclusion h_mem_503).toRingHom) ≫ ι)
    {W : X'.Opens} (h_analytic_53 : IsAffineOpen W) (hW : W ≤ π ⁻¹ᵁ (ι ''ᵁ ⊤))
    (hC : is_regular_common_divisor_on_open π ι am l W hW) :
    ∃ ρ : Spec Γ(X', W) ⟶ Spec (CommRingCat.of A'), ρ ≫ ι' = h_analytic_53.fromSpec := by
  classical
  set θ : A →+* Γ(X', W) := (affine_chart_to_sections π ι W hW).hom with h_arg_9025
  obtain ⟨hnz, height_ratio_le⟩ := hC
  have hmem : ∀ m, u m * (am l : K) ∈ A := fun m => by rw [hua m]; exact (am m).2
  have hs : ∀ m, ∃ s : Γ(X', W), θ (am m) = θ (am l) * s := fun m => height_ratio_le m
  choose s hs using hs
  obtain ⟨ψ, hψ⟩ := adjoin_generators_descent h_mem_503 u hu (am l) (by exact_mod_cast ha) hmem hgen θ
    hnz s (fun m => by
      have : (⟨u m * (am l : K), hmem m⟩ : A) = am m := Subtype.ext (hua m)
      rw [this, hs m, mul_comm])
  refine ⟨Spec.map (CommRingCat.ofHom ψ), ?_⟩
  have hg : SchemeGeometry_7.ideal_sheaf_condition_3 (J.comap (h_analytic_53.fromSpec ≫ π)) := by
    rw [← spec_map_chart_to_sections π ι W h_analytic_53 hW]
    refine ideal_sheaf_condition_of_principal J _ (θ (am l)) hnz ?_
    rw [show affine_chart_to_sections π ι W hW = CommRingCat.ofHom θ from rfl, chart_vanishing_ideal_base_change, blo_104,
      Ideal.map_span, ← Set.range_comp]
    apply le_antisymm
    · rw [Ideal.span_le]
      rintro _ ⟨m, rfl⟩
      exact Ideal.mem_span_singleton.mpr (height_ratio_le m)
    · rw [Ideal.span_singleton_le_iff_mem]
      exact Ideal.subset_span ⟨l, rfl⟩
  refine extension_hom_ext hπ hg ?_ rfl
  rw [Category.assoc, hι', ← Category.assoc, ← Spec.map_comp, ← CommRingCat.ofHom_comp, hψ]
  exact spec_map_chart_to_sections π ι W h_analytic_53 hW

theorem chart_vanishing_ideal_criterion {π : X' ⟶ X} {J : X.IdealSheafData} (hπ : SchemeGeometry_7.ideal_morphism_condition π J)
    {A A' : Subalgebra k K} (h_mem_503 : A ≤ A') {ι : Spec (CommRingCat.of A) ⟶ X} [IsOpenImmersion ι]
    {n : ℕ} {am : Fin n → A} (blo_104 : chart_vanishing_ideal_1 J ι = Ideal.span (Set.range am))
    (u : Fin n → K) (hu : ∀ m, u m ∈ A') (l : Fin n) (hua : ∀ m, u m * (am l : K) = am m)
    (hgen : ∀ y ∈ A', y ∈ Algebra.adjoin A (Set.range u)) (ha : am l ≠ 0)
    {ι' : Spec (CommRingCat.of A') ⟶ X'}
    (hι' : ι' ≫ π = Spec.map (CommRingCat.ofHom (Subalgebra.inclusion h_mem_503).toRingHom) ≫ ι)
    {W : X'.Opens} (h_analytic_53 : IsAffineOpen W) (hW : W ≤ π ⁻¹ᵁ (ι ''ᵁ ⊤))
    (hC : is_regular_common_divisor_on_open π ι am l W hW) {x' : X'} (hx : x' ∈ W) : ∃ q, ι'.base q = x' := by
  obtain ⟨ρ, hρ⟩ := affine_chart_of_ideal_span hπ h_mem_503 blo_104 u hu l hua hgen ha hι' h_analytic_53 hW hC
  have hx' : x' ∈ Set.range h_analytic_53.fromSpec.base := by rw [h_analytic_53.range_fromSpec]; exact hx
  obtain ⟨y, rfl⟩ := hx'
  exact ⟨ρ.base y, by rw [← hρ]; rfl⟩

end w_arith.Hyperbolic_1.IdealLocus
