module

public import P.IsAlgebraicOfMemAdjoin_M49428
public import P.TendstoUltrafilterOfBounded_M95557
import P.SquareCornerBounds_M62246

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Ari_102
universe u

structure CompleteValuedLattice.UltraproductQuotient {I : Type} (𝒰 : Ultrafilter I) (L : I → Type u) [∀ i, CompleteValuedLattice (L i)]
    (N : Type u) [CompleteValuedLattice N] where
  cls : LatticeHom (∀ i, L i) N
  surj : Function.Surjective cls
  matrix_parameter_pos : ∀ a, val (cls a) = exists_pointwise_ultrafilter_limit 𝒰 fun i => val (a i)
  bdd : ∃ C, ∀ᶠ i in (𝒰 : Filter I), paired_integrals_eq_diagonal (L i) ≤ C

theorem CompleteValuedLattice.exists_complete_valued_lattice_ultraproduct {I : Type} (𝒰 : Ultrafilter I) (L : I → Type u) [∀ i, CompleteValuedLattice (L i)]
    (C : ℝ)
    (h : ∀ᶠ i in (𝒰 : Filter I), paired_integrals_eq_diagonal (L i) ≤ C) :
    ∃ (N : Type u) (_ : CompleteValuedLattice N), Nonempty (CompleteValuedLattice.UltraproductQuotient 𝒰 L N) := by
  let _ := NaturalDensity.theta_transform_condition.ultraproduct_complete_valued_lattice h
  exact ⟨_, inferInstance, ⟨⟨NaturalDensity.theta_transform_condition.exists_multiple_of_eigenvalue_mem 𝒰 L, NaturalDensity.theta_transform_condition.mk_surjective_2,
    fun _ => rfl, C, h⟩⟩⟩

theorem CompleteValuedLattice.exists_complete_valued_lattice_ultraproduct_1 {I : Type} (𝒰 : Ultrafilter I) (L : I → Type u) [∀ i, CompleteValuedLattice (L i)]
    (C : ℝ)
    (h : ∀ i, paired_integrals_eq_diagonal (L i) ≤ C) : ∃ (N : Type u) (_ : CompleteValuedLattice N), Nonempty (CompleteValuedLattice.UltraproductQuotient 𝒰 L N) :=
  CompleteValuedLattice.exists_complete_valued_lattice_ultraproduct 𝒰 L C (.of_forall h)

namespace CompleteValuedLattice.UltraproductQuotient
variable {I : Type} {𝒰 : Ultrafilter I} {L : I → Type u} [∀ i, CompleteValuedLattice (L i)] {N : Type u} [CompleteValuedLattice N]
  (U : CompleteValuedLattice.UltraproductQuotient 𝒰 L N)

theorem tendsto_val_of_error_tendsto_zero (a : ∀ i, L i) : Tendsto (fun i => val (a i)) 𝒰 (𝓝 (val (U.cls a))) := by
  obtain ⟨C, hC⟩ := U.bdd
  exact U.matrix_parameter_pos a ▸ tendsto_ultrafilter_of_bounded_1 𝒰 (hC.mono fun i hi =>
    (abs_of_nonneg (CompleteValuedLattice.padic_val_rat_nonneg_of_abs_le_one _)).trans_le ((CompleteValuedLattice.val_le_total _).trans hi))

theorem tendsto_rel_zero_of_map (a b : ∀ i, L i) :
    Tendsto (fun i => Con_101.rel (a i) (b i)) 𝒰 (𝓝 (Con_101.rel (U.cls a) (U.cls b))) := by
  simpa only [Con_101.rel, InfHomClass.map_inf, Pi.inf_apply] using
    (U.tendsto_val_of_error_tendsto_zero a).sub (U.tendsto_val_of_error_tendsto_zero (a ⊓ b))

theorem tendsto_controlled_product_1 (a b : ∀ i, L i) :
    Tendsto (fun i => Con_101.is_term_conditional_prod (a i) (b i)) 𝒰 (𝓝 (Con_101.is_term_conditional_prod (U.cls a) (U.cls b))) := by
  simpa only [Con_101.is_term_conditional_prod, InfHomClass.map_inf, SupHomClass.map_sup, Pi.inf_apply,
    Pi.sup_apply] using
    (U.tendsto_val_of_error_tendsto_zero (a ⊔ b)).sub (U.tendsto_val_of_error_tendsto_zero (a ⊓ b))

theorem class_le_iff_rel_tendsto_zero {a b : ∀ i, L i} :
    U.cls a ≤ U.cls b ↔ Tendsto (fun i => Con_101.rel (a i) (b i)) 𝒰 (𝓝 0) :=
  ⟨fun h => by simpa [Con_101.ree_100 h] using U.tendsto_rel_zero_of_map a b,
    fun h => Con_101.le_of_rel_nonpos (tendsto_nhds_unique (U.tendsto_rel_zero_of_map a b) h).le⟩

theorem cls_eq_of_eventually_eq {a b : ∀ i, L i} (h : ∀ᶠ i in (𝒰 : Filter I), a i = b i) : U.cls a = U.cls b :=
  Con_101.eq_of_rel_add_rel_eq_zero <| tendsto_nhds_unique (U.tendsto_controlled_product_1 a b) <|
    tendsto_const_nhds.congr' (h.mono fun i hi => by simp [hi, Con_101.controlled_product_self])

theorem class_top : U.cls ⊤ = ⊤ :=
  let ⟨_, hb⟩ := U.surj ⊤
  top_unique (hb ▸ OrderHomClass.mono U.cls le_top)

theorem closure_bot : U.cls ⊥ = ⊥ :=
  let ⟨_, hb⟩ := U.surj ⊥
  bot_unique (hb ▸ OrderHomClass.mono U.cls bot_le)

include U in
theorem tendsto_scaled_residue_pairing : Tendsto (fun i => paired_integrals_eq_diagonal (L i)) 𝒰 (𝓝 (paired_integrals_eq_diagonal N)) := by
  simpa [paired_integrals_eq_diagonal, U.class_top] using U.tendsto_val_of_error_tendsto_zero ⊤

theorem exists_hom_of_period_map {L' : I → Type u} [∀ i, CompleteValuedLattice (L' i)] {N' : Type u} [CompleteValuedLattice N']
    (U' : CompleteValuedLattice.UltraproductQuotient 𝒰 L' N')
    (f : ∀ i, L i → L' i) (C : ℝ) (hf : ∀ᶠ i in (𝒰 : Filter I), Monotone (f i) ∧
      ∀ a b, b ≤ a → val (f i a) - val (f i b) ≤ C * (val a - val b)) :
    ∃ F : N →o N', (∀ a, F (U.cls a) = U'.cls fun i => f i (a i)) ∧
      ∀ a b, b ≤ a → val (F a) - val (F b) ≤ C * (val a - val b) := by
  choose rep hrep using U.surj
  have key a b : Con_101.rel (U'.cls fun i => f i (a i)) (U'.cls fun i => f i (b i)) ≤
      C * Con_101.rel (U.cls a) (U.cls b) :=
    le_of_tendsto_of_tendsto (U'.tendsto_rel_zero_of_map _ _) ((U.tendsto_rel_zero_of_map a b).const_mul C)
      (hf.mono fun i hi => by
        unfold Con_101.rel
        linarith [hi.2 _ (a i ⊓ b i) inf_le_left, Con_101.val_mono (hi.1.map_inf_le (a i) (b i))])
  have le a b (h : U.cls a ≤ U.cls b) : U'.cls (fun i => f i (a i)) ≤ U'.cls fun i => f i (b i) :=
    Con_101.le_of_rel_nonpos ((key a b).trans (by rw [Con_101.ree_100 h, mul_zero]))
  have mono : Monotone fun x => U'.cls fun i => f i (rep x i) :=
    fun y x h => le (rep y) (rep x) (by rwa [hrep, hrep])
  refine ⟨⟨_, mono⟩, fun a => le_antisymm (le _ _ (hrep _).le) (le _ _ (hrep _).ge),
    fun x y h => ?_⟩
  simpa only [OrderHom.coe_mk, hrep, Con_101.rel_eq_val_sup_sub, sup_eq_left.2 h, sup_eq_left.2 (mono h)]
    using key (rep x) (rep y)

end CompleteValuedLattice.UltraproductQuotient

end Ari_102
