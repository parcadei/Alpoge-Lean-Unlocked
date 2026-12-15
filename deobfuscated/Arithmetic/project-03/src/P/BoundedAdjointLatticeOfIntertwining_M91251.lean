module
public import P.IntermediateFieldDegreeBound_M20973

@[expose] public section

noncomputable section
namespace w_arith.tower_pairing_criterion.finite_feature_condition
open NumberField w_arith.V

variable {k L F : Type} [Field k] [Field L] [Algebra k L] [Field F] [NumberField F]

open Classical in
private def bounded_adjoint_lattice_of_intertwining (z : FieldValuedPoint L F) (S Ξ : Finset L) (w : FinitePlace F) : Finset L :=
  Ξ.filter fun u => (∀ c ∈ S, w (z.val c) = 1) → w (z.val u) = 1

private lemma mem_adjoint_lattice_iff {z : FieldValuedPoint L F} {S Ξ : Finset L} {w : FinitePlace F} {u : L} :
    u ∈ bounded_adjoint_lattice_of_intertwining z S Ξ w ↔ u ∈ Ξ ∧ ((∀ c ∈ S, w (z.val c) = 1) → w (z.val u) = 1) := by
  classical
  unfold bounded_adjoint_lattice_of_intertwining
  rw [Finset.mem_filter]

private lemma normalized_lattice_nonempty {z : FieldValuedPoint L F} {S Ξ : Finset L} {w : FinitePlace F} (h_loc_23822 : Ξ.Nonempty)
    (hunit : (∀ c ∈ S, w (z.val c) = 1) → ∃ u ∈ Ξ, w (z.val u) = 1) : (bounded_adjoint_lattice_of_intertwining z S Ξ w).Nonempty := by
  by_cases hS : ∀ c ∈ S, w (z.val c) = 1
  · obtain ⟨u, hu, hw⟩ := hunit hS
    exact ⟨u, mem_adjoint_lattice_iff.2 ⟨hu, fun _ => hw⟩⟩
  · obtain ⟨u, hu⟩ := h_loc_23822
    exact ⟨u, mem_adjoint_lattice_iff.2 ⟨hu, fun h => absurd h hS⟩⟩

theorem number_field_finite_set_bound_2 : intermediate_field_degree_bound := by
  intro k L F _ _ _ _ _ M _ D z S Ξ E h_loc_23822 house_zero_2 hunit h_loc_18716
  classical
  choose a ha using fun i (v : InfinitePlace F) =>
    Finset.exists_mem_eq_sup' (h_loc_23822 i) (fun u => v (z.val (D i u / u)))
  choose b hb using fun i (w : FinitePlace F) =>
    Finset.exists_mem_eq_sup' (normalized_lattice_nonempty (z := z) (S := S) (w := w) (h_loc_23822 i) (hunit w i))
      (fun u => w (z.val (D i u / u)))
  have h_mem_2374 : ∀ i v, a i v ∈ Ξ i := fun i v => (ha i v).1
  have h_mem_410 : ∀ i w, b i w ∈ Ξ i := fun i w => (mem_adjoint_lattice_iff.1 (hb i w).1).1
  refine ⟨fun i v => v (z.val (D i (a i v) / a i v)), fun i w => w (z.val (D i (b i w) / b i w)),
    fun i v => ?_, fun i w => ?_, fun i => ?_, fun i v u hu => ?_, fun i w u hu hadm => ?_,
    fun i v => ⟨a i v, h_mem_2374 i v, rfl⟩, ?_⟩
  · exact (AbsoluteValue.pos_iff _).2 (house_zero_2 i _ (h_mem_2374 i v))
  · exact (AbsoluteValue.pos_iff _).2 (house_zero_2 i _ (h_mem_410 i w))
  · refine ((Ξ i).finite_toSet.biUnion fun u hu =>
      FinitePlace.hasFiniteMulSupport (house_zero_2 i u hu)).subset fun w hw => ?_
    exact Set.mem_biUnion (h_mem_410 i w) hw
  · exact (Finset.le_sup' (fun u => v (z.val (D i u / u))) hu).trans_eq (ha i v).2
  · exact (Finset.le_sup' (fun u => w (z.val (D i u / u))) (mem_adjoint_lattice_iff.2 ⟨hu, hadm⟩)).trans_eq (hb i w).2
  · exact h_loc_18716 a b h_mem_2374 h_mem_410 fun w hS i => (mem_adjoint_lattice_iff.1 (hb i w).1).2 hS

end w_arith.tower_pairing_criterion.finite_feature_condition
