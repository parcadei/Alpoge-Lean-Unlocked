module
public import P.SubspaceComparisonOfNormScaling_M12337

@[expose] public section

noncomputable section
open scoped BigOperators ENNReal
open Filter Topology
namespace com_125.Field
open Ari_102

variable {O : Type} [CommRing O] {D : Type} [Fintype D]

structure PairedPrincipalPartBases (T : Closed_1) (ω : Module.Basis D ℤ O) (f : ℕ) where
  u : ∀ (κ : Type) [Fintype κ], T.Sub (κ × D)
  u' : ∀ (κ : Type) [Fintype κ], T.Sub (κ × D)
  pure : ∀ (κ : Type) [Fintype κ], T.PrincipalPartBasis (u κ)
  pure' : ∀ (κ : Type) [Fintype κ], T.PrincipalPartBasis (u' κ)
  der_100 : ∀ (κ : Type) [Fintype κ] [DecidableEq κ], indexed_submodule_condition T ω (u κ)
  prime_component_eq : ∀ (κ : Type) [Fintype κ] [DecidableEq κ], indexed_submodule_condition T ω (u' κ)
  op : ∀ {κ κ' : Type} [Fintype κ] [Fintype κ'] (t : Matrix κ' κ O), block_matrix_image T ω t (u κ) ≤ u κ'
  sup : ∀ (κ : Type) [Fintype κ], u κ ⊔ u' κ = T.o.pow (κ × D)
  inf : ∀ (κ : Type) [Fintype κ], u κ ⊓ u' κ = ⊥
  rk : ∀ (κ : Type) [Fintype κ], T.exi_111 (u κ) = f * Fintype.card κ

namespace PairedPrincipalPartBases
variable {T : Closed_1} {ω : Module.Basis D ℤ O} {f : ℕ} (B : PairedPrincipalPartBases T ω f) {κ κ' : Type} [Fintype κ]
  [Fintype κ']

def GeneratedFunctionAlgebra (S : T.Sub (κ × D)) : Prop := Tendsto (fun φ : ℝ => T.rel S (T.exists_uniform_valuation_bound_of_is_algebraic (-φ) (B.u κ))) atTop (𝓝 0)

theorem mem_adjoin_and_derivation : B.u κ ∈ T.C (κ × D) := (B.pure κ).1

theorem lift_mem_product_class : B.u' κ ∈ T.C (κ × D) := (B.pure' κ).1

theorem opposite_filtrations_inf_bot (a b : ℝ) : T.exists_uniform_valuation_bound_of_is_algebraic a (B.u κ) ⊓ T.exists_uniform_valuation_bound_of_is_algebraic b (B.u' κ) = ⊥ := by
  refine le_antisymm ?_ bot_le
  calc T.exists_uniform_valuation_bound_of_is_algebraic a (B.u κ) ⊓ T.exists_uniform_valuation_bound_of_is_algebraic b (B.u' κ) ≤ T.exists_uniform_valuation_bound_of_is_algebraic (min a b) (B.u κ) ⊓ T.exists_uniform_valuation_bound_of_is_algebraic (min a b) (B.u' κ) :=
        inf_le_inf (Closed_1.span_power_bound_antitone_1 (min_le_left a b) B.mem_adjoin_and_derivation) (Closed_1.span_power_bound_antitone_1 (min_le_right a b) B.lift_mem_product_class)
    _ = ⊥ := by rw [← Closed_1.shift_inf _ B.mem_adjoin_and_derivation B.lift_mem_product_class, B.inf, Closed_1.transform_bot_1]

theorem GeneratedFunctionAlgebra.mono {S S' : T.Sub (κ × D)} (h : B.GeneratedFunctionAlgebra S) (le : S' ≤ S) : B.GeneratedFunctionAlgebra S' :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h (fun _ => bot_le)
    (fun _ => rel_mono_left le _)

theorem GeneratedFunctionAlgebra.ana_100 {S S' : T.Sub (κ × D)} (h : B.GeneratedFunctionAlgebra S) (h' : B.GeneratedFunctionAlgebra S') : B.GeneratedFunctionAlgebra (S ⊔ S') := by
  have := h.add h'
  rw [add_zero] at this
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds this (fun _ => bot_le)
    (fun _ => rel_sup_le _ _ _)

theorem generated_function_algebra_universal : B.GeneratedFunctionAlgebra (B.u κ) := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with φ hφ
  refine (T.ree_100 ?_).symm
  calc B.u κ = T.exists_uniform_valuation_bound_of_is_algebraic 0 (B.u κ) := (Closed_1.zero_stage_eq_self B.mem_adjoin_and_derivation).symm
    _ ≤ T.exists_uniform_valuation_bound_of_is_algebraic (-φ) (B.u κ) := Closed_1.span_power_bound_antitone_1 (by linarith) B.mem_adjoin_and_derivation

theorem generated_algebra_bot : B.GeneratedFunctionAlgebra (⊥ : T.Sub (κ × D)) := GeneratedFunctionAlgebra.mono B (generated_function_algebra_universal B) bot_le

theorem GeneratedFunctionAlgebra.exists_uniform_valuation_bound_of_is_algebraic {S : T.Sub (κ × D)} (hS : S ∈ T.C (κ × D)) (h : B.GeneratedFunctionAlgebra S) (r : ℝ) : B.GeneratedFunctionAlgebra (T.exists_uniform_valuation_bound_of_is_algebraic r S) := by
  have h2 : Tendsto (fun φ : ℝ => φ + r) atTop atTop := tendsto_atTop_add_const_right _ r tendsto_id
  refine (h.comp h2).congr (fun φ => ?_)
  show T.rel S (T.exists_uniform_valuation_bound_of_is_algebraic (-(φ + r)) (B.u κ)) = T.rel (T.exists_uniform_valuation_bound_of_is_algebraic r S) (T.exists_uniform_valuation_bound_of_is_algebraic (-φ) (B.u κ))
  rw [← Closed_1.rel_transform_eq r hS (T.iterate_mem_ratio_closure _ _ B.mem_adjoin_and_derivation), ← Closed_1.matrix_pow_prod_add_single r _ B.mem_adjoin_and_derivation, show r + -(φ + r) = -φ by ring]

theorem generated_subspace_inf_bot {S : T.Sub (κ × D)} (h : B.GeneratedFunctionAlgebra S) (ψ : ℝ) : S ⊓ T.exists_uniform_valuation_bound_of_is_algebraic ψ (B.u' κ) = ⊥ := by
  set Z := S ⊓ T.exists_uniform_valuation_bound_of_is_algebraic ψ (B.u' κ)
  have key : ∀ φ : ℝ, T.rel Z ⊥ ≤ T.rel S (T.exists_uniform_valuation_bound_of_is_algebraic (-φ) (B.u κ)) := fun φ => by
    have int_109 : Z ⊓ T.exists_uniform_valuation_bound_of_is_algebraic (-φ) (B.u κ) = ⊥ := by
      refine le_antisymm ?_ bot_le
      calc Z ⊓ T.exists_uniform_valuation_bound_of_is_algebraic (-φ) (B.u κ) ≤ T.exists_uniform_valuation_bound_of_is_algebraic (-φ) (B.u κ) ⊓ T.exists_uniform_valuation_bound_of_is_algebraic ψ (B.u' κ) :=
            le_inf inf_le_right (inf_le_left.trans inf_le_right)
        _ = ⊥ := B.opposite_filtrations_inf_bot _ _
    calc T.rel Z ⊥ = T.rel Z (T.exists_uniform_valuation_bound_of_is_algebraic (-φ) (B.u κ)) := by rw [← int_109, T.rel_inf_right]
      _ ≤ _ := rel_mono_left inf_le_left _
  have h0 : T.rel Z ⊥ ≤ 0 := ge_of_tendsto' h key
  exact le_antisymm (T.strict (le_antisymm h0 bot_le)) bot_le

theorem relative_value_sup_invariant {S S' : T.Sub (κ × D)} (h : B.GeneratedFunctionAlgebra S) (h' : B.GeneratedFunctionAlgebra S') (ψ : ℝ) :
    T.rel (S ⊔ T.exists_uniform_valuation_bound_of_is_algebraic ψ (B.u' κ)) (S' ⊔ T.exists_uniform_valuation_bound_of_is_algebraic ψ (B.u' κ)) = T.rel S S' := by
  set V := T.exists_uniform_valuation_bound_of_is_algebraic ψ (B.u' κ)
  have hW : S ⊓ (S' ⊔ V) = S ⊓ S' := by
    refine le_antisymm ?_ (inf_le_inf_left _ le_sup_left)
    have h1 : S ⊓ (S' ⊔ V) ⊔ S' = S' := by
      have e := sup_inf_assoc_of_le_1 V (le_sup_right : S' ≤ S ⊓ (S' ⊔ V) ⊔ S')
      rw [inf_eq_right.2 (sup_le inf_le_right le_sup_left)] at e
      rw [e]
      have : V ⊓ (S ⊓ (S' ⊔ V) ⊔ S') = ⊥ := by
        refine le_antisymm ?_ bot_le
        calc V ⊓ (S ⊓ (S' ⊔ V) ⊔ S') ≤ (S ⊔ S') ⊓ V :=
              le_inf (inf_le_right.trans (sup_le_sup_right inf_le_left _)) inf_le_left
          _ = ⊥ := generated_subspace_inf_bot B (GeneratedFunctionAlgebra.ana_100 B h h') ψ
      rw [this, sup_bot_eq]
    exact le_inf inf_le_left (le_sup_left.trans h1.le)
  rw [rel_sup_eq_of_le_1 S (le_sup_right : V ≤ S' ⊔ V), ← T.rel_inf_right S (S' ⊔ V), hW, T.rel_inf_right]

theorem GeneratedFunctionAlgebra.frobenius_descent_of_stable {S : T.Sub (κ × D)} (h : B.GeneratedFunctionAlgebra S) (t : Matrix κ' κ O) : B.GeneratedFunctionAlgebra (block_matrix_image T ω t S) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h (fun _ => bot_le) (fun φ => ?_)
  have hle : block_matrix_image T ω t (T.exists_uniform_valuation_bound_of_is_algebraic (-φ) (B.u κ)) ≤ T.exists_uniform_valuation_bound_of_is_algebraic (-φ) (B.u κ') := by
    unfold block_matrix_image
    rw [← Closed_1.map_end_pow_apply _ _ B.mem_adjoin_and_derivation]
    exact (Closed_1.transform_le_transform_iff _ (T.matrix_mem_1 _ _ B.mem_adjoin_and_derivation) B.mem_adjoin_and_derivation).2 (B.op t)
  calc T.rel (block_matrix_image T ω t S) (T.exists_uniform_valuation_bound_of_is_algebraic (-φ) (B.u κ')) ≤ T.rel (block_matrix_image T ω t S) (block_matrix_image T ω t (T.exists_uniform_valuation_bound_of_is_algebraic (-φ) (B.u κ))) :=
        rel_antitone_right _ hle
    _ ≤ T.rel S (T.exists_uniform_valuation_bound_of_is_algebraic (-φ) (B.u κ)) := RelativeSubmoduleMeasure.rel_map_le _ _ _ _

theorem scaled_power_eq_sup (r : ℝ) : T.exists_uniform_valuation_bound_of_is_algebraic r (T.o.pow (κ × D)) = T.exists_uniform_valuation_bound_of_is_algebraic r (B.u κ) ⊔ T.exists_uniform_valuation_bound_of_is_algebraic r (B.u' κ) := by
  rw [← Closed_1.transform_sup _ B.mem_adjoin_and_derivation B.lift_mem_product_class, B.sup]

end PairedPrincipalPartBases

theorem indexed_submodule_condition_scale {T : Closed_1} {ω : Module.Basis D ℤ O} {κ : Type} [Fintype κ] [DecidableEq κ]
    {S : T.Sub (κ × D)} (hS : S ∈ T.C (κ × D)) (h : indexed_submodule_condition T ω S) (r : ℝ) : indexed_submodule_condition T ω (T.exists_uniform_valuation_bound_of_is_algebraic r S) := fun a => by
  unfold scalar_subobject_transform block_matrix_image at *
  rw [← Closed_1.map_end_pow_apply _ _ hS]
  exact (Closed_1.transform_le_transform_iff _ (T.matrix_mem_1 _ _ hS) hS).2 (h a)

end com_125.Field
