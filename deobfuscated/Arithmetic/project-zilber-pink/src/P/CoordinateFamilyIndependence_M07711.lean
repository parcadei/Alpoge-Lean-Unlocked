module
public import P.ExtendCoordinateFamily_M91243

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace com_125.Field.Quantitative_1.subspace_bound_condition.LocalFieldMeasure_3
open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone com_125 com_125.Field

theorem loc_of_observable {ν : Type} {G : ν → Type} {X : ∀ γ, characteristic_locus → G γ} (hX : Loc fun o γ => X γ o)
    {Γ : Type} {Z : characteristic_locus → Γ} (S : Finset ν) (int_109 : observable_relation Z (fun o (γ : S) => X γ o)) : Loc Z := by
  obtain ⟨J, blo_104⟩ := hX
  exact ⟨J, fun ω ω' h => int_109 ω ω' (funext fun γ => congrFun (blo_104 h) γ.1)⟩

theorem finite_prime_index_estimate [DecidableEq prime_measure_index] {ν : Type} {G : ν → Type} {X : ∀ γ, characteristic_locus → G γ} (g : residue_coordinate_space)
    (I : ν → Finset prime_measure_index) (hI : ∀ γ, DependsOn (prime_power_lift_condition_reindex g (X γ)) (I γ : Set prime_measure_index)) {Γ : Type} {Z : characteristic_locus → Γ}
    (S : Finset ν) (int_109 : observable_relation Z (fun o (γ : S) => X γ o)) :
    DependsOn (prime_power_lift_condition_reindex g Z) ((S.biUnion I : Finset prime_measure_index) : Set prime_measure_index) := by
  intro ω ω' h
  apply int_109
  funext γ
  apply hI γ.1
  intro n hn
  exact h n (Finset.mem_coe.mpr (Finset.mem_biUnion.mpr ⟨γ.1, γ.2, hn⟩))

theorem disjoint_bi_union_of_pairwise_disjoint [DecidableEq prime_measure_index] {ν : Type} {I : ν → Finset prime_measure_index}
    (hIp : Pairwise fun a b => Disjoint (I a) (I b)) {S S' : Finset ν} (hS : Disjoint S S') :
    Disjoint (S.biUnion I) (S'.biUnion I) := by
  rw [Finset.disjoint_biUnion_left]
  intro γ hγ
  rw [Finset.disjoint_biUnion_right]
  intro δ hδ
  exact hIp fun e => Finset.disjoint_left.mp hS hγ (e ▸ hδ)

theorem coordinate_family_independence {ν : Type} [Fintype ν] [DecidableEq ν] {G : ν → Type} [∀ γ, Fintype (G γ)]
    {X : ∀ γ, characteristic_locus → G γ} (hX : siegel_uniformization_1 fun o γ => X γ o) {κ : Type} [Fintype κ] {Γ : κ → Type}
    (Z : ∀ α, characteristic_locus → Γ α) (S : κ → Finset ν) (hS : Pairwise fun α β => Disjoint (S α) (S β))
    (int_109 : ∀ α, observable_relation (Z α) (fun o (γ : S α) => X γ o)) : joint_observable_condition Z := by
  classical
  obtain ⟨g, I, hIp, hI⟩ := (joint_iff_marginals_and_independence.mp hX).2.exists_reindex_disjoint_dependencies
  have hloc : ∀ α, Loc (Z α) := fun α => loc_of_observable hX.1 (S α) (int_109 α)
  have hg : joint_observable_condition fun α => prime_power_lift_condition_reindex g (Z α) :=
    FiniteMeasureModels.independent_of_disjoint_dependencies (I := fun α => (S α).biUnion I)
      (fun α => finite_prime_index_estimate g I hI (S α) (int_109 α))
      (fun a b hab => disjoint_bi_union_of_pairwise_disjoint hIp (hS hab))
  have ht : Loc (fun o α => Z α o) := by
    obtain ⟨J, blo_104⟩ := hX.1
    exact ⟨J, fun ω ω' h => funext fun α => int_109 α _ _ (funext fun γ => congrFun (blo_104 h) γ.1)⟩
  refine ⟨hloc, fun c => ?_⟩
  have e1 := FiniteMeasureModels.residue_compatible_of_local ht g c
  have h1 : (fun ω => ∀ α, Z α ω = c α) = fun ω => (fun o α => Z α o) ω = c :=
    funext fun ω => propext ⟨fun h => funext h, fun h α => congrFun h α⟩
  have h2 : (fun ω => ∀ α, prime_power_lift_condition_reindex g (Z α) ω = c α) = fun ω => prime_power_lift_condition_reindex g (fun o α => Z α o) ω = c :=
    funext fun ω => propext ⟨fun h => funext h, fun h α => congrFun h α⟩
  rw [h1, ← e1, ← h2, hg.2 c]
  exact Finset.prod_congr rfl fun α _ => FiniteMeasureModels.residue_compatible_of_local (hloc α) g (c α)

theorem indep_of_disjoint_coordinates {ν : Type} [Fintype ν] [DecidableEq ν] {G : ν → Type} [∀ γ, Fintype (G γ)]
    {X : ∀ γ, characteristic_locus → G γ} (hX : siegel_uniformization_1 fun o γ => X γ o) {Γ Δ : Type} {Z : characteristic_locus → Γ} {Z' : characteristic_locus → Δ}
    {S S' : Finset ν} (hS : Disjoint S S') (int_109 : observable_relation Z (fun o (γ : S) => X γ o))
    (hZ' : observable_relation Z' (fun o (γ : S') => X γ o)) : Indep Z Z' := by
  classical
  obtain ⟨g, I, hIp, hI⟩ := (joint_iff_marginals_and_independence.mp hX).2.exists_reindex_disjoint_dependencies
  have h := (indep_of_disjoint_supports (finite_prime_index_estimate g I hI S int_109) (finite_prime_index_estimate g I hI S' hZ')
    (disjoint_bi_union_of_pairwise_disjoint hIp hS)).prime_power_lift_condition_reindex g⁻¹
  have hinv : ∀ {T : Type} (Y : characteristic_locus → T), prime_power_lift_condition_reindex g⁻¹ (prime_power_lift_condition_reindex g Y) = Y := fun Y => by
    funext ω
    show Y (g.1.symm ((g⁻¹).1.symm ω)) = Y ω
    congr 1
    simp [Equiv.Perm.inv_def]
  rwa [hinv, hinv] at h

end com_125.Field.Quantitative_1.subspace_bound_condition.LocalFieldMeasure_3
