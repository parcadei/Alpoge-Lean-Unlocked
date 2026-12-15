module
public import P.ExistsReciprocalRelation_M84773

public section

noncomputable section
namespace w_arith.tower_pairing_criterion
namespace exists_reciprocal_relation

variable {k K : Type} [Field k] [Field K] [Algebra k K]

theorem exists_valuation_subring_nonunits {ι : Type} (g : ι → K)
    (h : ∀ P : MvPolynomial ι k, MvPolynomial.constantCoeff P = 0 → MvPolynomial.aeval g P ≠ 1) :
    ∃ V : ValuationSubring K, (∀ c : k, algebraMap k K c ∈ V) ∧ ∀ i, g i ∈ V.nonunits := by
  set f : MvPolynomial ι k →+* K := (MvPolynomial.aeval g : MvPolynomial ι k →ₐ[k] K).toRingHom with hf
  set I : Ideal f.range := Ideal.map f.rangeRestrict (RingHom.ker MvPolynomial.constantCoeff) with hI
  have hmem : ∀ y, y ∈ I ↔
      ∃ P ∈ RingHom.ker (MvPolynomial.constantCoeff (R := k) (σ := ι)), f.rangeRestrict P = y :=
    fun y => Ideal.mem_map_iff_of_surjective _ f.rangeRestrict_surjective
  have eva_108 : I ≠ ⊤ := by
    intro htop
    obtain ⟨P, hP, hP1⟩ := (hmem 1).1 (htop ▸ Submodule.mem_top)
    exact h P hP (by simpa [hf] using congrArg Subtype.val hP1)
  obtain ⟨V, h_loc_752, h_loc_15771⟩ := Ideal.image_subset_nonunits_valuationSubring I eva_108
  refine ⟨V, fun c => h_loc_752 (RingHom.mem_range.2 ⟨MvPolynomial.C c, by simp [hf]⟩), fun i => ?_⟩
  refine h_loc_15771 ⟨f.rangeRestrict (MvPolynomial.X i), (hmem _).2 ⟨_, ?_, rfl⟩, ?_⟩
  · simp
  · simp [hf]

def valuation_subring_ultralimit {α : Type} (𝒰 : Ultrafilter α) (W : α → ValuationSubring K) : ValuationSubring K where
  carrier := {x | ∀ᶠ i in (𝒰 : Filter α), x ∈ W i}
  mul_mem' {a b} ha hb := by
    simp only [Set.mem_ofPred_eq] at *
    exact (ha.and hb).mono fun i h => mul_mem h.1 h.2
  one_mem' := Filter.Eventually.of_forall fun i => (W i).one_mem
  add_mem' {a b} ha hb := by
    simp only [Set.mem_ofPred_eq] at *
    exact (ha.and hb).mono fun i h => add_mem h.1 h.2
  zero_mem' := Filter.Eventually.of_forall fun i => (W i).zero_mem
  neg_mem' {a} ha := by
    simp only [Set.mem_ofPred_eq] at *
    exact ha.mono fun i h => neg_mem h
  mem_or_inv_mem' x :=
    Ultrafilter.eventually_or.1 (Filter.Eventually.of_forall fun i => (W i).mem_or_inv_mem x)

end exists_reciprocal_relation

open exists_reciprocal_relation in
theorem reciprocal_relation : exists_reciprocal_relation := by
  intro k K U _ _ _ Y hY hcov
  by_contra hcon
  push Not at hcon
  choose φ h_loc_3172 h_loc_16527 using hcon
  have hW : ∀ Ξ : Finset U, ∃ V : ValuationSubring K,
      (∀ c : k, algebraMap k K c ∈ V) ∧ ∀ u : Ξ, φ Ξ u ∉ V := by
    intro Ξ
    obtain ⟨V, hk, hn⟩ := exists_valuation_subring_nonunits (fun u : Ξ => (φ Ξ u)⁻¹) (h_loc_16527 Ξ)
    exact ⟨V, hk, fun u => (V.inv_mem_nonunits_iff.1 (hn u)).resolve_left (hY _ _ (h_loc_3172 Ξ u))⟩
  choose W h_le_2487 h_mem_119 using hW
  let 𝒰 : Ultrafilter (Finset U) := Ultrafilter.of Filter.atTop
  obtain ⟨u, hu⟩ := hcov (valuation_subring_ultralimit 𝒰 W) fun c => Filter.Eventually.of_forall fun Ξ => h_le_2487 Ξ c
  have hY' : ∀ᶠ Ξ in (𝒰 : Filter (Finset U)), ∀ y ∈ Y u, y ∈ W Ξ :=
    (Filter.eventually_all_finset _).2 hu
  have hu' : ∀ᶠ Ξ in (𝒰 : Filter (Finset U)), u ∈ Ξ :=
    Ultrafilter.of_le Filter.atTop
      ((Filter.eventually_ge_atTop {u}).mono fun Ξ h => h (Finset.mem_singleton_self u))
  obtain ⟨Ξ, h_arg_2365, h_arg_4628⟩ := (hY'.and hu').exists
  exact h_mem_119 Ξ ⟨u, h_arg_4628⟩ (h_arg_2365 _ (h_loc_3172 Ξ ⟨u, h_arg_4628⟩))

end w_arith.tower_pairing_criterion
