module
public import P.FixedSubspaceFamily_M16644
import P.BoundedFiltration_M26432
import P.SmulEqLeftMulMatrix_M44585
import P.AlgebraicIndependentOfAdjoinEqTop_M59505
import P.GeneratedSublatticeSinf_M46035
import P.DisjointAverageNormDistBounds_M28661

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

noncomputable section
open scoped BigOperators NumberField NNReal
namespace com_125.Field
open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone

namespace FiniteGaloisSet

variable {X : Type*} [CompleteValuedLattice X]

def gen (C : Set X) : ℕ → Set X
  | 0 => {⊤, ⊥}
  | n + 1 => sInf '' 𝒫 (sSup '' 𝒫 Set.image2 (· ⊓ ·) C (gen C n))

theorem finite_iterated_galois_family {C : Set X} (hC : C.Finite) : ∀ n, (gen C n).Finite
  | 0 => ((Set.finite_singleton _).insert _)
  | n + 1 => (((hC.image2 _ (finite_iterated_galois_family hC n)).powerset.image _).powerset.image _)

theorem finite_lattice_closure_induction {𝒟 C : Set X} (hCf : C.Finite) (hC : C ⊆ 𝒟) (top : ⊤ ∈ 𝒟) (bot : ⊥ ∈ 𝒟)
    (inf : ∀ a ∈ 𝒟, ∀ b ∈ 𝒟, a ⊓ b ∈ 𝒟) (sup : ∀ s : Set X, s.Finite → s ⊆ 𝒟 → sSup s ∈ 𝒟)
    (sinf_minimal_primes_vanishing_ideal : ∀ s : Set X, s.Finite → s ⊆ 𝒟 → sInf s ∈ 𝒟) : ∀ n, gen C n ⊆ 𝒟
  | 0 => by
    rintro _ (rfl | rfl)
    · exact top
    · exact bot
  | n + 1 => by
    have h2 : Set.image2 (· ⊓ ·) C (gen C n) ⊆ 𝒟 := by
      rintro _ ⟨a, ha, b, hb, rfl⟩
      exact inf a (hC ha) b (finite_lattice_closure_induction hCf hC top bot inf sup sinf_minimal_primes_vanishing_ideal n hb)
    have f2 := hCf.image2 (· ⊓ ·) (finite_iterated_galois_family hCf n)
    have h1 : sSup '' 𝒫 Set.image2 (· ⊓ ·) C (gen C n) ⊆ 𝒟 := by
      rintro _ ⟨t, ht, rfl⟩
      exact sup t (f2.subset ht) (fun x hx => h2 (ht hx))
    have f1 := f2.powerset.image sSup
    rintro _ ⟨s, hs, rfl⟩
    exact sinf_minimal_primes_vanishing_ideal s (f1.subset hs) (fun x hx => h1 (hs hx))

theorem fold_step_mem_generated {C : Set X} :
    ∀ (l : List (Mri_100 X)), (∀ x ∈ l, Set.range x.step ⊆ C) → ∀ a : ℝ,
      (l.foldr (· ⊞₂ ·) 0).step a ∈ gen C l.length
  | [], _, a => by
    rw [List.foldr_nil, Mri_100.zero_step]
    split_ifs <;> simp [gen]
  | x :: l, hl, a => by
    have ih := fold_step_mem_generated l (fun y hy => hl y (List.mem_cons_of_mem x hy))
    have hr : Set.range (l.foldr (· ⊞₂ ·) 0).step ⊆ gen C l.length := by
      rintro _ ⟨b, rfl⟩
      exact ih b
    have hx : Set.range x.step ⊆ C := hl x List.mem_cons_self
    have hm := Mri_100.sum_step_mem_inf_sup_closure x (l.foldr (· ⊞₂ ·) 0) a
    rw [List.foldr_cons, List.length_cons]
    exact Set.image_mono (Set.powerset_mono.2 (Set.image_mono (Set.powerset_mono.2
      (Set.image2_subset hx hr)))) hm

theorem range_step_subset_singleton_filtration (c : ℝ≥0) (S : X) :
    Set.range (c • Mri_100.algebraic_independent_of_adjoin_eq_top S).step ⊆ insert ⊤ (insert ⊥ {S}) := by
  rintro _ ⟨b, rfl⟩
  by_cases hc : c = 0
  · rw [hc, Mri_100.smul_eq_left_mul_matrix, Mri_100.weighted_scale_zero, ← Mri_100.zero_eq_mk_zero, Mri_100.zero_step]
    split_ifs <;> simp
  · rw [Mri_100.smul_step_bounds hc, Mri_100.single_step_apply]
    split_ifs <;> simp

end FiniteGaloisSet

namespace GaloisStabilizers
open Ext
variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] (h : Ext L)

theorem exists_local_integral_chart {k : ℕ} (T : Fin k → h.W.M.Sub Unit) (hT : ∀ j, h.W.GeneratedSublattice (T j)) :
    ∃ F : Finset (h.W.M.Sub Unit), (∀ U ∈ F, h.W.GeneratedSublattice U) ∧
      ∀ (c : Fin k → ℝ≥0) (a : ℝ), (prime_power_fiber_scaling_finset_sum Finset.univ fun j => c j • Mri_100.algebraic_independent_of_adjoin_eq_top (T j)).step a ∈ F := by
  classical
  set C : Set (h.W.M.Sub Unit) := insert ⊤ (insert ⊥ (Set.range T)) with h_loc_13171
  have hCf : C.Finite := ((Set.finite_range T).insert _).insert _
  have top : h.W.GeneratedSublattice (⊤ : h.W.M.Sub Unit) := int_102.GeneratedSublattice.gen h.W.top_mem_place_system
  have hsub : FiniteGaloisSet.gen C k ⊆ {U | h.W.GeneratedSublattice U} := by
    refine FiniteGaloisSet.finite_lattice_closure_induction hCf ?_ top (int_102.GeneratedSublattice.bot Unit)
      (fun _ ha _ hb => int_102.GeneratedSublattice.inf ha hb) (fun s hs hs' => Fin_101.generated_sublattice_s_sup hs hs')
      (fun s hs hs' => Fin_101.generated_sublattice_sinf hs hs') k
    rintro _ (rfl | rfl | ⟨j, rfl⟩)
    · exact top
    · exact int_102.GeneratedSublattice.bot Unit
    · exact hT j
  refine ⟨(FiniteGaloisSet.finite_iterated_galois_family hCf k).toFinset, fun U hU => hsub ((Set.Finite.mem_toFinset _).1 hU),
    fun c a => ?_⟩
  rw [Set.Finite.mem_toFinset]
  have hl : ∀ x ∈ (Finset.univ.toList.map fun j => c j • Mri_100.algebraic_independent_of_adjoin_eq_top (T j)), Set.range x.step ⊆ C := by
    intro x hx
    obtain ⟨j, -, rfl⟩ := List.mem_map.1 hx
    refine (FiniteGaloisSet.range_step_subset_singleton_filtration (c j) (T j)).trans ?_
    rintro _ (rfl | rfl | rfl)
    · exact Set.mem_insert _ _
    · exact Set.mem_insert_of_mem _ (Set.mem_insert _ _)
    · exact Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ ⟨j, rfl⟩)
  have key := FiniteGaloisSet.fold_step_mem_generated _ hl a
  have hlen : (Finset.univ.toList.map fun j => c j • Mri_100.algebraic_independent_of_adjoin_eq_top (T j)).length = k := by simp
  rw [hlen] at key
  exact key

end GaloisStabilizers

end com_125.Field
