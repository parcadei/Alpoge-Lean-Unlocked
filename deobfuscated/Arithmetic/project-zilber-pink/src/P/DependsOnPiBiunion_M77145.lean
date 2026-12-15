module
public import P.BasisCoordinatesMod_M45971
public import P.IndepConstOfLoc_M06101

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

noncomputable section
namespace com_125.Field
open Ari_102 Ari_102.PrimeLocalAnalysis Ari_102.PrimeLocalAnalysis.FiniteMeasureModels

namespace FiniteIndexing

theorem exists_disjoint_reindexed_supports {D Γ : Type} [DecidableEq D] {V : characteristic_locus → Γ} (hV : Loc V) (J : Finset prime_measure_index)
    (s : Finset D) : ∃ (h : D → residue_coordinate_space) (I : D → Finset prime_measure_index), (∀ j ∈ s, DependsOn (prime_power_lift_condition_reindex (h j) V) (I j : Set prime_measure_index)) ∧
      (∀ j ∈ s, Disjoint J (I j)) ∧ ∀ i ∈ s, ∀ j ∈ s, i ≠ j → Disjoint (I i) (I j) := by
  induction s using Finset.induction_on with
  | empty => exact ⟨fun _ => 1, fun _ => ∅, by simp, by simp, by simp⟩
  | insert a s ha ih =>
    obtain ⟨h, I, h1, h2, h3⟩ := ih
    obtain ⟨g, I', hd, hg⟩ := exists_disjoint_dependency_set hV (J ∪ s.biUnion I)
    have blo_104 : Disjoint J I' := (Finset.disjoint_union_left.1 hd).1
    have hs : ∀ j ∈ s, Disjoint (I j) I' := (Finset.disjoint_biUnion_left _ _ _).1 (Finset.disjoint_union_left.1 hd).2
    have eva_108 : ∀ j ∈ s, j ≠ a := fun j hj e => ha (e ▸ hj)
    refine ⟨Function.update h a g, Function.update I a I', ?_, ?_, ?_⟩
    · intro j hj
      rcases Finset.mem_insert.1 hj with rfl | hj
      · simp only [Function.update_self]
        exact hg
      · simp only [Function.update_of_ne (eva_108 j hj)]
        exact h1 j hj
    · intro j hj
      rcases Finset.mem_insert.1 hj with rfl | hj
      · simp only [Function.update_self]
        exact blo_104
      · simp only [Function.update_of_ne (eva_108 j hj)]
        exact h2 j hj
    · intro i hi j hj hij
      rcases Finset.mem_insert.1 hi with hia | his
      · subst hia
        rcases Finset.mem_insert.1 hj with h_ne_28 | hjs
        · exact absurd h_ne_28.symm hij
        · simp only [Function.update_self, Function.update_of_ne (eva_108 j hjs)]
          exact (hs j hjs).symm
      · rcases Finset.mem_insert.1 hj with h_ne_28 | hjs
        · subst h_ne_28
          simp only [Function.update_self, Function.update_of_ne (eva_108 i his)]
          exact hs i his
        · simp only [Function.update_of_ne (eva_108 i his), Function.update_of_ne (eva_108 j hjs)]
          exact h3 i his j hjs hij

theorem depends_on_pi_biunion {D : Type} [Fintype D] {Γ : D → Type} {Y : ∀ j, characteristic_locus → Γ j} {I : D → Finset prime_measure_index}
    (h : ∀ j, DependsOn (Y j) (I j : Set prime_measure_index)) :
    DependsOn (fun ω j => Y j ω) ((Finset.univ.biUnion I : Finset prime_measure_index) : Set prime_measure_index) := by
  intro x y hxy
  funext j
  exact h j fun n hn => hxy n (Finset.mem_coe.2 (Finset.mem_biUnion.2 ⟨j, Finset.mem_univ _, hn⟩))

theorem joint_observable_reindex {σ : Type} [Fintype σ] {Γ : σ → Type} {Z : ∀ α, characteristic_locus → Γ α} (h : joint_observable_condition Z) (g : residue_coordinate_space) :
    joint_observable_condition fun α => prime_power_lift_condition_reindex g (Z α) := by
  refine ⟨fun α => (h.1 α).prime_power_lift_condition_reindex g, fun c => ?_⟩
  have hl : Loc fun ω => ∀ α, Z α ω = c α := (Loc.wei_100 h.1).comp (fun z => ∀ α, z α = c α)
  rw [show (fun ω => ∀ α, prime_power_lift_condition_reindex g (Z α) ω = c α) = prime_power_lift_condition_reindex g (fun ω => ∀ α, Z α ω = c α) from rfl, frame_matrix_reindex_eq g hl,
    h.2 c]
  refine Finset.prod_congr rfl fun α _ => ?_
  have hl' : Loc fun ω => Z α ω = c α := (h.1 α).comp (fun z => z = c α)
  rw [show (fun ω => prime_power_lift_condition_reindex g (Z α) ω = c α) = prime_power_lift_condition_reindex g (fun ω => Z α ω = c α) from rfl, frame_matrix_reindex_eq g hl']

end FiniteIndexing

theorem indep_coordinate_families {σ : Type} [Fintype σ] {Γ Δ : σ → Type} {A : ∀ α, characteristic_locus → Γ α} {B : ∀ α, characteristic_locus → Δ α}
    (h : joint_observable_condition fun α => exi_114 (A α) (B α)) (h' : ∀ α, Indep (A α) (B α)) :
    Indep (fun ω α => A α ω) (fun ω α => B α ω) := by
  classical
  haveI : ∀ α, Fintype (Set.range (exi_114 (A α) (B α))) := fun α => (h.1 α).finite_range_of_map_mem_finset.fintype
  let T : ∀ α, characteristic_locus → Set.range (exi_114 (A α) (B α)) := fun α ω => ⟨exi_114 (A α) (B α) ω, ω, rfl⟩
  have hT : joint_observable_condition T := by
    refine ⟨fun α => (h.1 α).smooth_curve_pair_function fun ω ω' e => Subtype.ext e, fun c => ?_⟩
    have e1 : thi_100 (fun ω => ∀ α, T α ω = c α) = thi_100 (fun ω => ∀ α, exi_114 (A α) (B α) ω = (c α).1) :=
      frame_matrix_congr fun ω => forall_congr' fun α => ⟨fun e => congrArg Subtype.val e, fun e => Subtype.ext e⟩
    rw [e1, h.2 fun α => (c α).1]
    exact Finset.prod_congr rfl fun α _ => frame_matrix_congr fun ω => ⟨fun e => Subtype.ext e, fun e => congrArg Subtype.val e⟩
  exact com_125.indep_pi_of_coordinatewise_1 hT (A := A) (B := B) (fun α ω ω' e => congrArg Prod.fst (congrArg Subtype.val e))
    (fun α ω ω' e => congrArg Prod.snd (congrArg Subtype.val e)) h'

theorem indep_of_observable_factors {D Γ Δ Θ : Type} [Fintype D] [DecidableEq D] [Fintype Γ] {L : D → characteristic_locus → Γ}
    (hL : siegel_uniformization_1 fun ω j => L j ω) {Z : characteristic_locus → Θ} (hi : Indep (fun ω j => L j ω) Z) {ℓ : characteristic_locus → Γ} (hℓ : siegel_uniformization_1 ℓ)
    {W : characteristic_locus → Δ} (hW : Loc W) :
    ∃ g : D → residue_coordinate_space, (∀ j, prime_power_lift_condition_reindex (g j) ℓ = L j) ∧ joint_observable_condition (fun j => exi_114 (L j) (prime_power_lift_condition_reindex (g j) W)) ∧
      Indep (fun ω j => (L j ω, prime_power_lift_condition_reindex (g j) W ω)) Z := by
  obtain ⟨complex_block_matrix, h_loc_16021⟩ := hi.2.1
  obtain ⟨h, I, h1, h2, h3⟩ := FiniteIndexing.exists_disjoint_reindexed_supports (hℓ.1.exi_114 hW) complex_block_matrix (Finset.univ : Finset D)
  let C : D → characteristic_locus → Γ × Δ := fun j => prime_power_lift_condition_reindex (h j) (exi_114 ℓ W)
  have h_loc_21180 : ∀ j, DependsOn (C j) (I j : Set prime_measure_index) := fun j => h1 j (Finset.mem_univ _)
  have hlo_148 : Pairwise fun i j => Disjoint (I i) (I j) := fun i j hij =>
    h3 i (Finset.mem_univ _) j (Finset.mem_univ _) hij
  have hdis : Disjoint (Finset.univ.biUnion I) complex_block_matrix :=
    (Finset.disjoint_biUnion_left _ _ _).2 fun j _ => (h2 j (Finset.mem_univ _)).symm
  have h_loc_11710 : ∀ j, DependsOn (prime_power_lift_condition_reindex (h j) ℓ) (I j : Set prime_measure_index) := fun j =>
    depends_on_of_observable (h_loc_21180 j) fun ω ω' e => congrArg Prod.fst e
  have h_loc_23 : siegel_uniformization_1 fun ω j => prime_power_lift_condition_reindex (h j) ℓ ω :=
    joint_iff_marginals_and_independence.2 ⟨fun j => hℓ.prime_power_lift_condition_reindex (h j), independent_of_disjoint_dependencies h_loc_11710 hlo_148⟩
  have h_le_5885 : Indep (fun ω j => prime_power_lift_condition_reindex (h j) ℓ ω) Z := indep_of_disjoint_supports (FiniteIndexing.depends_on_pi_biunion h_loc_11710) h_loc_16021 hdis
  obtain ⟨k, val_151, valuation_condition_of_analytic_hypotheses⟩ := weight_three_modular_form_comparison (h_le_5885.1.exi_114 h_le_5885.2.1) (hi.1.exi_114 hi.2.1)
    (joint_law_eq_of_uniform_indep h_le_5885 hi (uniformizations_equivalent h_loc_23 hL) fun _ => rfl)
  have c1 : ∀ j, prime_power_lift_condition_reindex (k * h j) ℓ = L j := by
    intro j
    rw [reindex_mul]
    funext ω
    exact congrFun (congrFun val_151 ω) j
  have c2 : ∀ j, exi_114 (L j) (prime_power_lift_condition_reindex (k * h j) W) = prime_power_lift_condition_reindex k (C j) := by
    intro j
    rw [← c1 j, reindex_mul, reindex_mul]
    rfl
  refine ⟨fun j => k * h j, c1, ?_, ?_⟩
  · rw [show (fun j => exi_114 (L j) (prime_power_lift_condition_reindex (k * h j) W)) = fun j => prime_power_lift_condition_reindex k (C j) from funext c2]
    exact FiniteIndexing.joint_observable_reindex (independent_of_disjoint_dependencies h_loc_21180 hlo_148) k
  · have e : (fun ω j => (L j ω, prime_power_lift_condition_reindex (k * h j) W ω)) = prime_power_lift_condition_reindex k (fun ω j => C j ω) := by
      funext ω j
      exact congrFun (c2 j) ω
    have h_loc_21661 : Indep (fun ω j => C j ω) Z := indep_of_disjoint_supports (FiniteIndexing.depends_on_pi_biunion h_loc_21180) h_loc_16021 hdis
    have := h_loc_21661.prime_power_lift_condition_reindex k
    rw [valuation_condition_of_analytic_hypotheses] at this
    rw [e]
    exact this

end com_125.Field
