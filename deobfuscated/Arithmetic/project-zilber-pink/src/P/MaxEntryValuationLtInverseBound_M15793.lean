module
public import P.ExistsBoundedIndexSpanningFamily_M73675
public import P.UniformBasisCoordinates_M00621
public import P.ExistsUnitBasisImage_M90820

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

noncomputable section
open scoped BigOperators NumberField
namespace com_125.Field
open Ari_102 Ari_102.PrimeLocalAnalysis

variable {L : Type} [Field L] [NumberField L] {D : Type} [Fintype D] [DecidableEq D]

namespace FiniteFieldFamilies
open BasisCoordinates
variable {b : Module.Basis D ℤ (𝓞 L)} {c : ℝ} (G : IntegralBasisPrimeParameters b c)

def max_101 (NoetherianSetSystem : ℕ) : Fin G.n ⊕ Fin 1 → ℕ := Sum.elim (fun k => G.MonotoneOrbitBounds k) (fun _ => NoetherianSetSystem)

instance nonzero_entry_valuation_bound (NoetherianSetSystem : ℕ) [NeZero NoetherianSetSystem] (α : Fin G.n ⊕ Fin 1) : NeZero (max_101 G NoetherianSetSystem α) := by
  rcases α with k | _
  · exact G.orbit_bound_ne_zero k
  · exact (inferInstance : NeZero NoetherianSetSystem)

def derivation_minor_term {NoetherianSetSystem : ℕ} (T : characteristic_locus → mem_of_coordinate_extension D NoetherianSetSystem) : (α : Fin G.n ⊕ Fin 1) → characteristic_locus → mem_of_coordinate_extension D (max_101 G NoetherianSetSystem α)
  | Sum.inl k => G.X k
  | Sum.inr _ => T

def thr_101 {NoetherianSetSystem : ℕ} (T : characteristic_locus → mem_of_coordinate_extension D NoetherianSetSystem) (j : ℕ) : characteristic_locus → 𝓞 L :=
  if j < G.n then fun ω => exists_uniform_adjoint_residual_bound b (G.X j ω) else fun ω => exists_uniform_adjoint_residual_bound b (T ω)

def prime_coordinate_family_equiv (NoetherianSetSystem : ℕ) : ((k : Fin G.n) → mem_of_coordinate_extension D (G.MonotoneOrbitBounds k)) × mem_of_coordinate_extension D NoetherianSetSystem →+
    ((α : Fin G.n ⊕ Fin 1) → mem_of_coordinate_extension D (max_101 G NoetherianSetSystem α)) where
  toFun p α := match α with
    | Sum.inl k => p.1 k
    | Sum.inr _ => p.2
  map_zero' := by funext α; rcases α with k | _ <;> rfl
  map_add' x y := by funext α; rcases α with k | _ <;> rfl

theorem finite_index_surjective (NoetherianSetSystem : ℕ) : Function.Surjective (prime_coordinate_family_equiv G NoetherianSetSystem) := by
  intro f
  refine ⟨(fun k => f (Sum.inl k), f (Sum.inr 0)), ?_⟩
  funext α
  rcases α with k | i
  · rfl
  · obtain rfl : i = 0 := Subsingleton.elim _ _
    rfl

theorem siegel_uniformization_minor {NoetherianSetSystem : ℕ} [NeZero NoetherianSetSystem] (T : characteristic_locus → mem_of_coordinate_extension D NoetherianSetSystem)
    (hT : siegel_uniformization_1 fun ω => ((fun k : Fin G.n => G.X k ω), T ω)) :
    siegel_uniformization_1 fun ω α => derivation_minor_term G T α ω := by
  have h := siegel_uniformization_1.comp hT (prime_condition_of_surjective (prime_coordinate_family_equiv G NoetherianSetSystem) (finite_index_surjective G NoetherianSetSystem))
  have e : (fun ω α => derivation_minor_term G T α ω) = (prime_coordinate_family_equiv G NoetherianSetSystem) ∘ (fun ω => ((fun k : Fin G.n => G.X k ω), T ω)) := by
    funext ω α
    rcases α with k | _ <;> rfl
  rw [e]
  exact h

def split_base_coordinates : ((k : Fin G.n) → mem_of_coordinate_extension D (G.MonotoneOrbitBounds k)) × mem_of_coordinate_extension D G.B₀ × mem_of_coordinate_extension D G.is_conjugate_at_level × (Fin G.N → mem_of_coordinate_extension D G.is_conjugate_at_level × mem_of_coordinate_extension D G.B₀) →+
    ((k : Fin G.n) → mem_of_coordinate_extension D (G.MonotoneOrbitBounds k)) × mem_of_coordinate_extension D G.B₀ where
  toFun p := (p.1, p.2.1)
  map_zero' := rfl
  map_add' _ _ := rfl

def split_conjugate_coordinates : ((k : Fin G.n) → mem_of_coordinate_extension D (G.MonotoneOrbitBounds k)) × mem_of_coordinate_extension D G.B₀ × mem_of_coordinate_extension D G.is_conjugate_at_level × (Fin G.N → mem_of_coordinate_extension D G.is_conjugate_at_level × mem_of_coordinate_extension D G.B₀) →+
    ((k : Fin G.n) → mem_of_coordinate_extension D (G.MonotoneOrbitBounds k)) × mem_of_coordinate_extension D G.is_conjugate_at_level where
  toFun p := (p.1, p.2.2.1)
  map_zero' := rfl
  map_add' _ _ := rfl

theorem uniform_coordinates_pair_z : siegel_uniformization_1 fun ω => ((fun k : Fin G.n => G.X k ω), G.Z ω) :=
  siegel_uniformization_1.comp G.eventually_norm_sub_fderiv_le_second_variable (prime_condition_of_surjective (split_base_coordinates G) (by rintro ⟨x, z⟩; exact ⟨(x, z, 0, 0), rfl⟩))

theorem uniform_coordinates_pair_r : siegel_uniformization_1 fun ω => ((fun k : Fin G.n => G.X k ω), G.R ω) :=
  siegel_uniformization_1.comp G.eventually_norm_sub_fderiv_le_second_variable (prime_condition_of_surjective (split_conjugate_coordinates G) (by rintro ⟨x, z⟩; exact ⟨(x, 0, z, 0), rfl⟩))

theorem base_le_orbit_bound_1 (k : ℕ) : G.B₀ ≤ G.MonotoneOrbitBounds k := Nat.le_mul_of_pos_left _ (pow_pos G.q₀.2.pos _)

theorem exists_bounded_orbit_family_1 {NoetherianSetSystem : ℕ} [NeZero NoetherianSetSystem] (T : characteristic_locus → mem_of_coordinate_extension D NoetherianSetSystem)
    (hT : siegel_uniformization_1 fun ω => ((fun k : Fin G.n => G.X k ω), T ω)) (m : ℕ) [NeZero m] (h_le_1496 : m ≤ G.B₀)
    (h_loc_17958 : m ≤ NoetherianSetSystem) :
    ∃ F : characteristic_locus → (Fin (G.n + 1) → mem_of_coordinate_extension D m), siegel_uniformization_1 F ∧ ∀ j : Fin (G.n + 1),
      thi_100 (fun ω => F ω j ≠ basis_coordinates_mod b m (thr_101 G T j ω)) ≤
        if (j : ℕ) < G.n then (Fintype.card D : ℝ) * m / G.B₀ else (Fintype.card D : ℝ) * m / NoetherianSetSystem := by
  have hX := siegel_uniformization_minor G T hT
  have hm : ∀ α, m ≤ max_101 G NoetherianSetSystem α := by
    rintro (k | _)
    · exact le_trans h_le_1496 (base_le_orbit_bound_1 G k)
    · exact h_loc_17958
  obtain ⟨F', Q, hu, -, he⟩ := residue_uniformization_estimate (fun _ => b) hX (ResidueSums.loc_const ()) (ResidueSums.indep_const_of_loc hX.1) hm
  beta_reduce at he
  let e : ((α : Fin G.n ⊕ Fin 1) → mem_of_coordinate_extension D m × (D → Fin (max_101 G NoetherianSetSystem α / m))) ≃
      ((Fin G.n ⊕ Fin 1) → mem_of_coordinate_extension D m) × ((α : Fin G.n ⊕ Fin 1) → (D → Fin (max_101 G NoetherianSetSystem α / m))) :=
    { toFun := fun f => (fun α => (f α).1, fun α => (f α).2)
      invFun := fun p α => (p.1 α, p.2 α)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have hF' : siegel_uniformization_1 fun o α => F' α o :=
    FiniteMeasureModels.siegel_uniformization_fst_of_prod_1 (E' := fun o α => Q α o) (FiniteMeasureModels.siegel_uniformization_comp_equiv hu e)
  have orbit_height : ∀ α, thi_100 (fun o => F' α o ≠ basis_coordinates_mod b m (exists_uniform_adjoint_residual_bound b (derivation_minor_term G T α o))) ≤
      Fintype.card D * (m : ℝ) / max_101 G NoetherianSetSystem α := by
    intro α
    refine le_trans (ResidueSums.event_functional_mono ?_) (he α)
    intro o eva_108 heq
    apply eva_108
    rw [heq, basis_coordinates_mod_add, basis_coordinates_mod_zsmul, add_zero, basis_coordinates_mod_lift_1]
  refine ⟨fun ω j => F' (finSumFinEquiv.symm j) ω,
    FiniteMeasureModels.siegel_uniformization_comp_equiv hF' (Equiv.arrowCongr finSumFinEquiv (Equiv.refl _)), ?_⟩
  rintro ⟨j, hj⟩
  simp only [Fin.val_mk]
  by_cases hjn : j < G.n
  · have hs : finSumFinEquiv.symm (⟨j, hj⟩ : Fin (G.n + 1)) = Sum.inl ⟨j, hjn⟩ :=
      finSumFinEquiv_symm_apply_castAdd (⟨j, hjn⟩ : Fin G.n)
    have hl : thr_101 G T j = fun ω => exists_uniform_adjoint_residual_bound b (derivation_minor_term G T (Sum.inl ⟨j, hjn⟩) ω) := by
      unfold thr_101
      rw [ite_eq_left hjn]
      rfl
    rw [ite_eq_left hjn, hs, hl]
    refine le_trans (orbit_height _) (div_le_div_of_nonneg_left (by positivity) (by exact_mod_cast G.base_bound_pos) ?_)
    exact_mod_cast base_le_orbit_bound_1 G j
  · obtain rfl : j = G.n := by omega
    have hs : finSumFinEquiv.symm (⟨G.n, hj⟩ : Fin (G.n + 1)) = Sum.inr 0 :=
      finSumFinEquiv_symm_apply_natAdd (0 : Fin 1)
    have hl : thr_101 G T G.n = fun ω => exists_uniform_adjoint_residual_bound b (derivation_minor_term G T (Sum.inr 0) ω) := by
      unfold thr_101
      rw [ite_eq_right (lt_irrefl _)]
      rfl
    rw [ite_eq_right (lt_irrefl _), hs, hl]
    exact orbit_height _

theorem sum_fin_eq_mul_add_last (n : ℕ) (A B : ℝ) :
    ∑ j : Fin (n + 1), (if (j : ℕ) < n then A else B) = n * A + B := by
  rw [Fin.sum_univ_castSucc]
  simp [Fin.val_last]

end FiniteFieldFamilies
end com_125.Field
