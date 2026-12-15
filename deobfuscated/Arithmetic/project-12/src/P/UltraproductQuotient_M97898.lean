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

structure CompleteValuedLattice.UltraproductQuotient {I : Type} (𝒰 : Ultrafilter I) (L : I → Type u) [∀ i, CompleteValuedLattice (L i)] (N : Type u) [CompleteValuedLattice N] where
  cls : LatticeHom (∀ i, L i) N
  surj : Function.Surjective cls
  matrix_parameter_pos : ∀ a, val (cls a) = exists_pointwise_ultrafilter_limit 𝒰 fun i => val (a i)
  bdd : ∃ C, ∀ᶠ i in (𝒰 : Filter I), paired_integrals_eq_diagonal (L i) ≤ C
theorem CompleteValuedLattice.exists_complete_valued_lattice_ultraproduct {I : Type} (𝒰 : Ultrafilter I) (L : I → Type u) [∀ i, CompleteValuedLattice (L i)] (C : ℝ)
    (h : ∀ᶠ i in (𝒰 : Filter I), paired_integrals_eq_diagonal (L i) ≤ C) :
    ∃ (N : Type u) (_ : CompleteValuedLattice N), Nonempty (CompleteValuedLattice.UltraproductQuotient 𝒰 L N) :=
  letI := NaturalDensity.theta_transform_condition.ultraproduct_complete_valued_lattice h
  ⟨NaturalDensity.theta_transform_condition 𝒰 L, this, ⟨⟨NaturalDensity.theta_transform_condition.exists_multiple_of_eigenvalue_mem 𝒰 L, NaturalDensity.theta_transform_condition.mk_surjective_2, fun _ => rfl, C, h⟩⟩⟩
theorem CompleteValuedLattice.exists_complete_valued_lattice_ultraproduct_1 {I : Type} (𝒰 : Ultrafilter I) (L : I → Type u) [∀ i, CompleteValuedLattice (L i)] (C : ℝ)
    (h : ∀ i, paired_integrals_eq_diagonal (L i) ≤ C) : ∃ (N : Type u) (_ : CompleteValuedLattice N), Nonempty (CompleteValuedLattice.UltraproductQuotient 𝒰 L N) :=
  CompleteValuedLattice.exists_complete_valued_lattice_ultraproduct 𝒰 L C (.of_forall h)
namespace CompleteValuedLattice.UltraproductQuotient
variable {I : Type} {𝒰 : Ultrafilter I} {L : I → Type u} [∀ i, CompleteValuedLattice (L i)] {N : Type u} [CompleteValuedLattice N]
  (U : CompleteValuedLattice.UltraproductQuotient 𝒰 L N)
theorem tendsto_val_of_error_tendsto_zero (a : ∀ i, L i) : Tendsto (fun i => val (a i)) 𝒰 (𝓝 (val (U.cls a))) :=
  let ⟨_, hC⟩ := U.bdd
  U.matrix_parameter_pos a ▸ NaturalDensity.tendsto_value_ultrafilter_limit hC a
theorem tendsto_rel_zero_of_map (a b : ∀ i, L i) :
    Tendsto (fun i => Con_101.rel (a i) (b i)) 𝒰 (𝓝 (Con_101.rel (U.cls a) (U.cls b))) := by
  rw [Con_101.rel, ← InfHomClass.map_inf]
  exact (U.tendsto_val_of_error_tendsto_zero a).sub (U.tendsto_val_of_error_tendsto_zero (a ⊓ b))
theorem tendsto_controlled_product_1 (a b : ∀ i, L i) :
    Tendsto (fun i => Con_101.is_term_conditional_prod (a i) (b i)) 𝒰 (𝓝 (Con_101.is_term_conditional_prod (U.cls a) (U.cls b))) := by
  simpa only [Con_101.derivation_correction_formula] using (U.tendsto_rel_zero_of_map a b).add (U.tendsto_rel_zero_of_map b a)
theorem class_le_iff_rel_tendsto_zero {a b : ∀ i, L i} :
    U.cls a ≤ U.cls b ↔ Tendsto (fun i => Con_101.rel (a i) (b i)) 𝒰 (𝓝 0) :=
  ⟨fun h => Con_101.ree_100 h ▸ U.tendsto_rel_zero_of_map a b,
    fun h => Con_101.le_of_rel_nonpos (tendsto_nhds_unique (U.tendsto_rel_zero_of_map a b) h).le⟩
theorem cls_eq_of_eventually_eq {a b : ∀ i, L i} (h : ∀ᶠ i in (𝒰 : Filter I), a i = b i) : U.cls a = U.cls b :=
  Con_101.eq_of_rel_add_rel_eq_zero (tendsto_nhds_unique (U.tendsto_controlled_product_1 a b) (NaturalDensity.SquareCornerBounds.corner_bounds_of_eventually_eq h))
theorem class_top : U.cls ⊤ = ⊤ :=
  let ⟨_, ha⟩ := U.surj ⊤
  top_unique (ha.ge.trans (OrderHomClass.mono U.cls le_top))
theorem closure_bot : U.cls ⊥ = ⊥ :=
  let ⟨_, ha⟩ := U.surj ⊥
  bot_unique ((OrderHomClass.mono U.cls bot_le).trans ha.le)
include U in
theorem tendsto_scaled_residue_pairing : Tendsto (fun i => paired_integrals_eq_diagonal (L i)) 𝒰 (𝓝 (paired_integrals_eq_diagonal N)) := by
  have h := U.tendsto_val_of_error_tendsto_zero ⊤
  rwa [U.class_top] at h
theorem exists_hom_of_period_map {L' : I → Type u} [∀ i, CompleteValuedLattice (L' i)] {N' : Type u} [CompleteValuedLattice N'] (U' : CompleteValuedLattice.UltraproductQuotient 𝒰 L' N')
    (f : ∀ i, L i → L' i) (C : ℝ) (hf : ∀ᶠ i in (𝒰 : Filter I), Monotone (f i) ∧
      ∀ a b, b ≤ a → val (f i a) - val (f i b) ≤ C * (val a - val b)) :
    ∃ F : N →o N', (∀ a, F (U.cls a) = U'.cls fun i => f i (a i)) ∧
      ∀ a b, b ≤ a → val (F a) - val (F b) ≤ C * (val a - val b) := by
  have key : ∀ a b, U.cls a ≤ U.cls b → (U'.cls fun i => f i (a i)) ≤ U'.cls fun i => f i (b i) := fun a b hab => by
    refine U'.class_le_iff_rel_tendsto_zero.2 (squeeze_zero' (.of_forall fun _ => Con_101.rel_nonneg ..) (hf.mono fun i hi => ?_)
      (by simpa using (U.class_le_iff_rel_tendsto_zero.1 hab).const_mul C))
    exact (sub_le_sub_left (Con_101.val_mono (hi.1.map_inf_le _ _)) _).trans (hi.2 _ _ inf_le_left)
  choose r hr using U.surj
  have hF : ∀ a, (U'.cls fun i => f i (r (U.cls a) i)) = U'.cls fun i => f i (a i) := fun a =>
    le_antisymm (key _ _ (hr _).le) (key _ _ (hr _).ge)
  refine ⟨⟨fun x => U'.cls fun i => f i (r x i), fun x y hxy => key _ _ (by rwa [hr, hr])⟩, hF, fun x y hxy => ?_⟩
  obtain ⟨a, rfl⟩ := U.surj x
  obtain ⟨b, rfl⟩ : ∃ b, U.cls (a ⊓ b) = y := ⟨r y, by rw [InfHomClass.map_inf, hr, inf_eq_right.2 hxy]⟩
  change val (U'.cls fun i => f i (r (U.cls a) i)) - val (U'.cls fun i => f i (r (U.cls (a ⊓ b)) i)) ≤ _
  rw [hF, hF]
  exact le_of_tendsto_of_tendsto ((U'.tendsto_val_of_error_tendsto_zero _).sub (U'.tendsto_val_of_error_tendsto_zero _))
    (((U.tendsto_val_of_error_tendsto_zero a).sub (U.tendsto_val_of_error_tendsto_zero (a ⊓ b))).const_mul C) (hf.mono fun i hi => hi.2 _ _ inf_le_left)
end CompleteValuedLattice.UltraproductQuotient

end Ari_102
