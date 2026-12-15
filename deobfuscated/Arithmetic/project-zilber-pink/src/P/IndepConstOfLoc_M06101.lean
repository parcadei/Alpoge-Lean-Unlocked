module

public import P.FlatUltrafilterModel_M04735

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

noncomputable section
open scoped BigOperators
namespace com_125
open Ari_102 Ari_102.PrimeLocalAnalysis Ari_102.PrimeLocalAnalysis.FiniteMeasureModels

variable {σ : Type} [Fintype σ] [DecidableEq σ] {Λ : σ → Type} [∀ α, Fintype (Λ α)] {T : ∀ α, characteristic_locus → Λ α}

open Classical in
theorem joint_observable_of_pointwise (hT : joint_observable_condition T) {Δ : σ → Type} {A : ∀ α, characteristic_locus → Δ α}
    (hA : ∀ α, observable_relation (A α) (T α)) : joint_observable_condition A := by
  refine ⟨fun α => (hT.1 α).smooth_curve_pair_function (hA α), fun c => ?_⟩
  let S : ∀ α, Finset (Λ α) := fun α => Finset.univ.filter fun v => ∃ ω, T α ω = v ∧ A α ω = c α
  have hS : ∀ α ω, A α ω = c α ↔ T α ω ∈ S α := by
    intro α ω
    constructor
    · intro h
      exact Finset.mem_filter.2 ⟨Finset.mem_univ _, ω, rfl, h⟩
    · intro h
      obtain ⟨ω', h1, h2⟩ := (Finset.mem_filter.1 h).2
      exact (hA α ω' ω h1).symm.trans h2
  have hloc : Loc fun ω α => T α ω := Loc.wei_100 hT.1
  have e1 : thi_100 (fun ω => ∀ α, A α ω = c α) = thi_100 (fun ω => (fun α => T α ω) ∈ Fintype.piFinset S) := by
    refine frame_matrix_congr fun ω => ?_
    rw [Fintype.mem_piFinset]
    exact forall_congr' fun α => hS α ω
  have e2 : thi_100 (fun ω => (fun α => T α ω) ∈ Fintype.piFinset S) =
      ∑ v ∈ Fintype.piFinset S, ∏ α, thi_100 (fun ω => T α ω = v α) := by
    rw [frame_predicate_rename hloc (· ∈ Fintype.piFinset S) (s := Finset.univ) (fun _ => Finset.mem_univ _)]
    simp only [Finset.filter_mem_eq_inter, Finset.univ_inter]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [← hT.2 v]
    exact frame_matrix_congr fun ω => funext_iff
  have spe_100 : ∀ α, thi_100 (fun ω => A α ω = c α) = ∑ u ∈ S α, thi_100 (fun ω => T α ω = u) := by
    intro α
    rw [frame_matrix_congr fun ω => hS α ω]
    rw [frame_predicate_rename (hT.1 α) (· ∈ S α) (s := Finset.univ) (fun _ => Finset.mem_univ _)]
    simp only [Finset.filter_mem_eq_inter, Finset.univ_inter]
  rw [e1, e2, Finset.prod_congr rfl fun α _ => spe_100 α, Finset.prod_univ_sum]

theorem indep_pi_of_coordinatewise_1 (hT : joint_observable_condition T) {Δ Δ' : σ → Type} {A : ∀ α, characteristic_locus → Δ α} {B : ∀ α, characteristic_locus → Δ' α}
    (hA : ∀ α, observable_relation (A α) (T α)) (hB : ∀ α, observable_relation (B α) (T α)) (hi : ∀ α, Indep (A α) (B α)) :
    Indep (fun ω α => A α ω) (fun ω α => B α ω) := by
  have hAB : ∀ α, observable_relation (exi_114 (A α) (B α)) (T α) := fun α ω ω' h =>
    Prod.ext (hA α ω ω' h) (hB α ω ω' h)
  have iA := joint_observable_of_pointwise hT hA
  have mem_period_index_set := joint_observable_of_pointwise hT hB
  have h_loc_9411 := joint_observable_of_pointwise hT hAB
  refine ⟨Loc.wei_100 iA.1, Loc.wei_100 mem_period_index_set.1, fun a b => ?_⟩
  have e1 : thi_100 (fun ω => (fun α => A α ω) = a ∧ (fun α => B α ω) = b) =
      thi_100 (fun ω => ∀ α, exi_114 (A α) (B α) ω = (a α, b α)) := by
    refine frame_matrix_congr fun ω => ?_
    simp only [funext_iff, Prod.mk.injEq, exi_114]
    exact forall_and.symm
  have e2 : thi_100 (fun ω => (fun α => A α ω) = a) = thi_100 (fun ω => ∀ α, A α ω = a α) :=
    frame_matrix_congr fun ω => funext_iff
  have spe_100 : thi_100 (fun ω => (fun α => B α ω) = b) = thi_100 (fun ω => ∀ α, B α ω = b α) :=
    frame_matrix_congr fun ω => funext_iff
  rw [e1, e2, spe_100, h_loc_9411.2, iA.2, mem_period_index_set.2, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun α _ => ?_
  rw [← (hi α).2.2]
  refine frame_matrix_congr fun ω => ?_
  simp only [exi_114, Prod.mk.injEq]

theorem indep_projections_of_uniform_equiv {Λ₀ Λ₁ Λ₂ : Type} [Fintype Λ₀] [Fintype Λ₁] [Fintype Λ₂] {M : characteristic_locus → Λ₀}
    (hM : siegel_uniformization_1 M) (e : Λ₀ ≃ Λ₁ × Λ₂) : Indep (fun ω => (e (M ω)).1) (fun ω => (e (M ω)).2) := by
  have h := siegel_uniformization_comp_equiv hM e
  have h' : siegel_uniformization_1 (exi_114 (fun ω => (e (M ω)).1) (fun ω => (e (M ω)).2)) := by
    simpa [exi_114] using h
  exact (uniform_pair_iff.1 h').2.2

theorem indep_const_of_loc {Γ₀ h_loc_24364 : Type} (c : Γ₀) {B : characteristic_locus → h_loc_24364} (hB : Loc B) : Indep (fun _ : characteristic_locus => c) B := by
  refine ⟨⟨∅, fun _ _ _ => rfl⟩, hB, fun a b => ?_⟩
  by_cases h : c = a
  · subst h
    rw [probability_eq_one_of_forall (A := fun _ : characteristic_locus => c = c) fun _ => rfl, one_mul]
    exact frame_matrix_congr fun ω => ⟨fun h => h.2, fun h => ⟨rfl, h⟩⟩
  · rw [measure_eq_zero_of_forall_not (A := fun _ : characteristic_locus => c = a) fun _ => h, zero_mul]
    exact measure_eq_zero_of_forall_not fun ω h' => h h'.1

theorem joint_observable_of_independent_sum {ι : Type} [Fintype ι] {Γ Δ : ι → Type} {Z : ∀ j, characteristic_locus → Γ j} {Z' : ∀ j, characteristic_locus → Δ j}
    (hP : joint_observable_condition fun j => exi_114 (Z j) (Z' j)) (hi : ∀ j, Indep (Z j) (Z' j)) :
    joint_observable_condition (fun x : ι ⊕ ι => Sum.rec (motive := fun x => characteristic_locus → Sum.elim Γ Δ x) Z Z' x) := by
  refine ⟨fun x => ?_, fun c => ?_⟩
  · cases x with
    | inl j => exact (hi j).1
    | inr j => exact (hi j).2.1
  · have e1 : thi_100 (fun ω => ∀ x : ι ⊕ ι, Sum.rec (motive := fun x => characteristic_locus → Sum.elim Γ Δ x) Z Z' x ω = c x) =
        thi_100 (fun ω => ∀ j, exi_114 (Z j) (Z' j) ω = (c (Sum.inl j), c (Sum.inr j))) := by
      refine frame_matrix_congr fun ω => ?_
      simp only [Sum.forall, exi_114]
      exact ⟨fun h j => Prod.ext (h.1 j) (h.2 j),
        fun h => ⟨fun a => congrArg Prod.fst (h a), fun b => congrArg Prod.snd (h b)⟩⟩
    have e2 := hP.2 fun j => (c (Sum.inl j), c (Sum.inr j))
    simp only at e2
    refine e1.trans (e2.trans ?_)
    rw [Fintype.prod_sum_type, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun j _ => ?_
    exact (frame_matrix_congr fun ω => ⟨fun h => ⟨congrArg Prod.fst h, congrArg Prod.snd h⟩, fun h => Prod.ext h.1 h.2⟩).trans
      ((hi j).2.2 (c (Sum.inl j)) (c (Sum.inr j)))

end com_125
