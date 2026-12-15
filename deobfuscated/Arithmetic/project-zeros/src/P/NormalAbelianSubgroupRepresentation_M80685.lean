module

public import P.FiniteGroupNormCondition_M55825
public import P.ProjOfMemSame_M09104
public import P.IsolateWeightComponent_M97638

@[expose] public section

namespace ExtendedRiemannHypothesis_1

open scoped Classical

open Module

theorem normal_abelian_subgroup_representation {H : Type} [Group H] [Fintype H] {W : Type} [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
    (τ : Representation ℂ H W) (hirr : representation_norm_condition τ) (h_loc_9240 : Function.Injective τ)
    (A : Subgroup H) (hA : A.Normal) (h_loc_13737 : ∀ a ∈ A, ∀ b ∈ A, a * b = b * a)
    (hnc : ¬ A ≤ Subgroup.center H) :
    ∃ (S : Subgroup H) (W' : Type) (_ : AddCommGroup W') (_ : Module ℂ W')
      (_ : FiniteDimensional ℂ W') (τ' : Representation ℂ S W'),
      S ≠ ⊤ ∧ ∀ h : H, τ.character h = induced_function_condition S τ'.character h := by
  haveI := hirr.1
  have hind : iSupIndep (PolynomialOperatorNorms.isolate_weight_component τ A) := PolynomialOperatorNorms.weight_components_independent τ h_loc_13737
  have htop : ⨆ χ, PolynomialOperatorNorms.isolate_weight_component τ A χ = ⊤ := PolynomialOperatorNorms.sup_weight_components_eq_top τ h_loc_13737
  letI : Fintype {χ : A → ℂ // PolynomialOperatorNorms.isolate_weight_component τ A χ ≠ ⊥} :=
    hind.fintypeNeBotOfFiniteDimensional
  letI : MulAction H {χ : A → ℂ // PolynomialOperatorNorms.isolate_weight_component τ A χ ≠ ⊥} := PolynomialOperatorNorms.weight_space_action τ hA
  set V : {χ : A → ℂ // PolynomialOperatorNorms.isolate_weight_component τ A χ ≠ ⊥} → Submodule ℂ W :=
    fun i => PolynomialOperatorNorms.isolate_weight_component τ A i.1
  have h_loc_14924 : iSupIndep V := hind.comp Subtype.val_injective
  have h_loc_6661 : ⨆ i, V i = ⊤ := by
    rw [← htop]
    exact iSup_ne_bot_subtype (PolynomialOperatorNorms.isolate_weight_component τ A)
  have h_loc_22504 : ∀ (g : H) (i : {χ : A → ℂ // PolynomialOperatorNorms.isolate_weight_component τ A χ ≠ ⊥}),
      ∀ v ∈ V i, τ g v ∈ V (g • i) :=
    fun g i v wed_100 => PolynomialOperatorNorms.representation_maps_weight_space τ hA g i.1 v wed_100
  obtain ⟨i₀⟩ : Nonempty {χ : A → ℂ // PolynomialOperatorNorms.isolate_weight_component τ A χ ≠ ⊥} := by
    by_contra h
    rw [not_nonempty_iff] at h
    have hb : ⨆ i, V i = ⊥ := iSup_of_empty _
    exact bot_ne_top (hb.symm.trans h_loc_6661)
  have trace_bound_of_entry_bounds : ∀ i, ∃ x : H, x • i₀ = i :=
    InvariantProjections.exists_smul_eq_of_irreducible V h_loc_14924 τ h_loc_22504 i₀ hirr (fun i => i.2)
  refine ⟨MulAction.stabilizer H i₀, V i₀, inferInstance, inferInstance, inferInstance,
    InvariantProjections.stabilizer_representation V τ h_loc_22504 i₀, ?_,
    InvariantProjections.character_eq_induced_character V h_loc_14924 h_loc_6661 τ h_loc_22504 i₀ trace_bound_of_entry_bounds⟩
  intro hS
  apply hnc
  have szp_100 : ∀ i, i = i₀ := fun i => by
    obtain ⟨x, rfl⟩ := trace_bound_of_entry_bounds i
    have hx : x ∈ MulAction.stabilizer H i₀ := by
      rw [hS]
      exact Subgroup.mem_top x
    exact MulAction.mem_stabilizer_iff.mp hx
  have hV : ∀ v : W, v ∈ V i₀ := fun v => by
    have wed_100 : v ∈ ⨆ i, V i := h_loc_6661 ▸ Submodule.mem_top
    rwa [show (⨆ i, V i) = V i₀ from
      le_antisymm (iSup_le fun i => by rw [szp_100 i]) (le_iSup V i₀)] at wed_100
  intro a ha
  rw [Subgroup.mem_center_iff]
  intro g
  apply h_loc_9240
  refine LinearMap.ext fun v => ?_
  have h1 : ∀ w : W, τ a w = i₀.1 ⟨a, ha⟩ • w := fun w =>
    (PolynomialOperatorNorms.mem_weight_space_iff_3 τ A).mp (hV w) ⟨a, ha⟩
  rw [map_mul, map_mul, Module.End.mul_apply, Module.End.mul_apply, h1, h1, map_smul]

end ExtendedRiemannHypothesis_1
