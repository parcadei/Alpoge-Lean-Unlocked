module
public import P.LocalNumberFieldValuationCondition_M62110
public import P.ExistsAnalyticInverseAdd_M62924

@[expose] public section

noncomputable section

namespace w_arith.MonotoneChainCompleteness.is_normalized_valuation
open AlgebraicGeometry Module w_arith.V.SchemeSetting_1 w_arith.MonotoneChainCompleteness w_arith.MonotoneChainCompleteness.ProperIntegralVariety

variable {k : Type} [Field k] {V : ProperIntegralVariety k}

private theorem exists_differential_expansion_2 (h_loc_13771 : intermediate_field_arithmetic_condition) {x : V.X}
    {z : Fin V.dim → V.K} (hz : ∀ i, formal_series_relation x (z i))
    (hgen : ∀ f, formal_series_relation x f → ∃ c : Fin V.dim → V.K, (∀ l, formal_series_relation x (c l)) ∧
      KaehlerDifferential.D k V.K f = ∑ l, c l • KaehlerDifferential.D k V.K (z l))
    {ω : ⋀[V.K]^V.dim Ω[V.K⁄k]} (hω : top_form_regular_at x ω) :
    ∃ s, formal_series_relation x s ∧ ω = s • plucker_coordinates z := by
  obtain ⟨T, c, a, hc, ha, rfl⟩ := hω
  choose y hy using hz
  choose c' hc' using hc
  choose a' ha' using ha
  obtain ⟨s, hs⟩ := h_loc_13771 k V.K (V.X.presheaf.stalk x) V.dim y (fun b => by
    obtain ⟨e, he, hD⟩ := hgen _ ⟨b, rfl⟩
    choose e' lie_bracket_eq_zero_of_ne using he
    exact ⟨e', by simp only [lie_bracket_eq_zero_of_ne, hy]; exact hD⟩) T c' a'
  refine ⟨algebraMap _ V.K s, ⟨s, rfl⟩, ?_⟩
  simp only [hc', ha', hy] at hs
  exact hs

private theorem plucker_ne_zero_and_spans (hK : number_field_valuation_approximation) {z : Fin V.dim → V.K}
    (hz : LinearIndependent V.K fun l => KaehlerDifferential.D k V.K (z l)) :
    plucker_coordinates z ≠ 0 ∧ ∀ ω : ⋀[V.K]^V.dim Ω[V.K⁄k], ∃ g : V.K, ω = g • plucker_coordinates z := by
  have hr := hK k V
  have := FiniteDimensional.of_rank_eq_nat hr
  have hcard : Fintype.card (Fin V.dim) = finrank V.K Ω[V.K⁄k] := by
    rw [Fintype.card_fin, finrank_eq_of_rank_eq hr]
  let b : Basis (Fin V.dim) V.K Ω[V.K⁄k] :=
    Basis.mk hz (hz.span_eq_top_of_card_eq_finrank' hcard).ge
  have hwz : plucker_coordinates z = exteriorPower.ιMulti V.K V.dim b :=
    congrArg _ (funext fun l => (Basis.mk_apply hz _ l).symm)
  let φ := exteriorPower.alternatingMapLinearEquiv b.det
  have hφ : φ (plucker_coordinates z) = 1 := by
    rw [hwz, exteriorPower.alternatingMapLinearEquiv_apply_ιMulti, Basis.det_self]
  have key : ∀ v, exteriorPower.ιMulti V.K V.dim v = b.det v • plucker_coordinates z := by
    intro v
    have h := b.ext_alternating (f := exteriorPower.ιMulti V.K V.dim (M := Ω[V.K⁄k]))
      (g := (LinearMap.toSpanSingleton V.K _ (plucker_coordinates z)).compAlternatingMap b.det) fun i hi => by
        let σ : Equiv.Perm (Fin V.dim) := Equiv.ofBijective i (Finite.injective_iff_bijective.1 hi)
        change exteriorPower.ιMulti V.K V.dim (b ∘ σ) = b.det (b ∘ σ) • plucker_coordinates z
        rw [AlternatingMap.map_perm, AlternatingMap.map_perm, Basis.det_self, hwz]
        simp only [Units.smul_def]
        exact (smul_one_smul V.K _ _).symm
    exact congrArg (fun F => F v) h
  refine ⟨fun h => by simp [h] at hφ, fun ω => ⟨φ ω, ?_⟩⟩
  have local_valuation_transfer_of_variable_family : (LinearMap.id : ⋀[V.K]^V.dim Ω[V.K⁄k] →ₗ[V.K] _) =
      (LinearMap.toSpanSingleton V.K _ (plucker_coordinates z)) ∘ₗ φ := by
    refine exteriorPower.linearMap_ext (AlternatingMap.ext fun v => ?_)
    simp only [LinearMap.compAlternatingMap_apply, LinearMap.id_apply, LinearMap.comp_apply,
      LinearMap.toSpanSingleton_apply, φ, exteriorPower.alternatingMapLinearEquiv_apply_ιMulti]
    exact key v
  exact congrArg (fun F => F ω) local_valuation_transfer_of_variable_family

private theorem exists_open_series_neighborhood {ι : Type} [Finite ι] {x : V.X} {c : ι → V.K}
    (hc : ∀ i, formal_series_relation x (c i)) :
    ∃ W : V.X.Opens, x ∈ W ∧ ∀ y ∈ W, ∀ i, formal_series_relation y (c i) := by
  choose W hxW hW using fun i => exists_generic_open_formal_series_relation (hc i)
  exact ⟨⟨⋂ i, (W i : Set V.X), isOpen_iInter_of_finite fun i => (W i).isOpen⟩,
    Set.mem_iInter.2 hxW, fun y hy i => hW i y (Set.mem_iInter.1 hy i)⟩

private theorem exists_affine_spec_preimage (x : V.X) : ∃ U : V.X.affineOpens, x ∈ U.1 := by
  obtain ⟨_, ⟨U, hU, rfl⟩, hxU, -⟩ :=
    V.X.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ x) isOpen_univ
  exact ⟨⟨U, hU⟩, hxU⟩

private theorem exists_cartier_divisor_of_top_form (hCE : affine_generators_exist) (hCB : number_field_valuation_condition_199)
    (hK : number_field_valuation_approximation) (h_loc_13771 : intermediate_field_arithmetic_condition) (ω : ⋀[V.K]^V.dim Ω[V.K⁄k]) (hω : ω ≠ 0) :
    ∃ D : V.CartierDivisor, D.is_admissible_volume_form ω := by
  choose U hxU using fun x : V.X => exists_affine_spec_preimage x
  choose s t ht using fun x => hCE k V (U x) ⟨x, hxU x⟩
  choose I hI hgen using fun x => hCB k V (U x) (s x) (t x) x (ht x) (hxU x)
  have hreg : ∀ x, ∀ y ∈ (U x).1, ∀ j, formal_series_relation y (t x j) := fun x y hy j =>
    ((ht x) (t x j)).2 (Algebra.subset_adjoin ⟨j, rfl⟩) y hy
  have commuting_matrix_polynomial_relation := fun x => plucker_ne_zero_and_spans hK (z := t x ∘ I x) (hI x)
  choose g hg using fun x => (commuting_matrix_polynomial_relation x).2 ω
  have hg0 : ∀ x, g x ≠ 0 := fun x h => hω (by rw [hg x, h, zero_smul])
  have h_loc_19040 : ∀ x, ∃ W : V.X.Opens, x ∈ W ∧ ∀ y ∈ W, y ∈ (U x).1 ∧ ∀ f, formal_series_relation y f →
      ∃ c : Fin V.dim → V.K, (∀ l, formal_series_relation y (c l)) ∧
        KaehlerDifferential.D k V.K f = ∑ l, c l • KaehlerDifferential.D k V.K ((t x ∘ I x) l) := by
    intro x
    choose c hc hD using fun j => hgen x (t x j) (hreg x x (hxU x) j)
    obtain ⟨W, hxW, hW⟩ := exists_open_series_neighborhood (x := x)
      (c := fun p : Fin (s x) × Fin V.dim => c p.1 p.2) fun p => hc p.1 p.2
    refine ⟨W ⊓ (U x).1, ⟨hxW, hxU x⟩, fun y hy => ⟨hy.2, fun f hf => ?_⟩⟩
    obtain ⟨J, -, blo_104⟩ := hCB k V (U x) (s x) (t x) y (ht x) hy.2
    obtain ⟨e, he, hDf⟩ := blo_104 f hf
    refine ⟨fun l => ∑ m, e m * c (J m) l, fun l => ?_, ?_⟩
    · exact (localRing_1 y).sum_mem fun m _ => (localRing_1 y).mul_mem (he m) (hW y hy.1 (J m, l))
    · simp only [Function.comp_apply, Finset.sum_smul, mul_smul]
      rw [hDf, Finset.sum_comm]
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [hD (J m), Finset.smul_sum]
  choose W hxW hW using h_loc_19040
  have h_loc_14065 : ∀ x y, y ∈ W x → ∀ ω', top_form_regular_at y ω' →
      ∃ a, formal_series_relation y a ∧ ω' = a • plucker_coordinates (t x ∘ I x) := fun x y hy _ h =>
    exists_differential_expansion_2 h_loc_13771 (fun i => hreg x y (hW x y hy).1 (I x i)) (hW x y hy).2 h
  have hwx : ∀ x y, y ∈ (U x).1 → top_form_regular_at y (plucker_coordinates (t x ∘ I x)) := fun x y hy =>
    ⟨1, fun _ => 1, fun _ => t x ∘ I x, fun _ => (localRing_1 y).one_mem,
      fun _ i => hreg x y hy (I x i), by rw [Fin.sum_univ_one, one_smul]⟩
  have h_loc_12721 : ∀ x y, y ∈ W x → formal_series_relation y (g x / g y) := by
    intro x y hy
    obtain ⟨a, ha, he⟩ := h_loc_14065 x y hy _ (hwx y y (hW y y (hxW y)).1)
    have h : g x = g y * a := smul_left_injective V.K (commuting_matrix_polynomial_relation x).1 (by
      simp only
      rw [← hg x, mul_smul, ← he, ← hg y])
    rw [h, mul_div_cancel_left₀ _ (hg0 y)]
    exact ha
  have h_mem_1936 : ∀ x y, y ∈ W x → formal_series_relation y (g y / g x) := by
    intro x y hy
    obtain ⟨a, ha, he⟩ := h_loc_14065 y y (hxW y) _ (hwx x y (hW x y hy).1)
    have h : g y = g x * a := smul_left_injective V.K (commuting_matrix_polynomial_relation y).1 (by
      simp only
      rw [← hg y, mul_smul, ← he, ← hg x])
    rw [h, mul_div_cancel_left₀ _ (hg0 x)]
    exact ha
  refine ⟨⟨g, fun x => ⟨W x, hxW x, fun y hy => ⟨div_ne_zero (hg0 x) (hg0 y), h_loc_12721 x y hy,
    by rw [inv_div]; exact h_mem_1936 x y hy⟩⟩⟩, hω, fun x f => ⟨fun h => ?_, fun h => ?_⟩⟩
  · obtain ⟨a, ha, he⟩ := h_loc_14065 x x (hxW x) _ h
    have period_pairing_add_left_1 : f * g x = a := smul_left_injective V.K (commuting_matrix_polynomial_relation x).1 (by
      simp only
      rw [mul_smul, ← hg x, he])
    exact period_pairing_add_left_1 ▸ ha
  · refine ⟨1, fun _ => f * g x, fun _ => t x ∘ I x, fun _ => h,
      fun _ i => hreg x x (hxU x) (I x i), ?_⟩
    rw [Fin.sum_univ_one, mul_smul, ← hg x]

end w_arith.MonotoneChainCompleteness.is_normalized_valuation

namespace w_arith.MonotoneChainCompleteness
open AlgebraicGeometry w_arith.MonotoneChainCompleteness.is_normalized_valuation

theorem valuation_normalized : is_normalized_valuation := by
  intro hCE _ hCB hK h_loc_13771 k _ V
  refine ⟨fun ω hω => exists_cartier_divisor_of_top_form hCE hCB hK h_loc_13771 ω hω, ?_⟩
  obtain ⟨U, hU⟩ := exists_affine_spec_preimage (genericPoint V.X)
  obtain ⟨s, t, ht⟩ := hCE k V U ⟨_, hU⟩
  obtain ⟨I, hI, -⟩ := hCB k V U s t _ ht hU
  obtain ⟨D, hD⟩ := exists_cartier_divisor_of_top_form hCE hCB hK h_loc_13771 _
    (plucker_ne_zero_and_spans hK (z := t ∘ I) hI).1
  exact ⟨D, _, hD⟩

end w_arith.MonotoneChainCompleteness
