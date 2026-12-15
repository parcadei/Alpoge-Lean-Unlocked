import P.CommonValuationCriteria_M26430
import P.FgAdjoinAndIsTranscendenceBasis_M44677

noncomputable section

open IntermediateField Module
open scoped NNReal

namespace w_arith.IntermediateFieldIndependence_2.ValuationOverField

section Linear

variable {Ω V : Type} [Field Ω] [AddCommGroup V] [Module Ω V]

theorem valued_family_append_left {b : Valuation Ω ℝ≥0} {ν : V → ℝ≥0} {r s : ℕ} {e : Fin r → V}
    {e' : Fin s → V} (h : valued_family_condition b ν (Fin.append e e')) : valued_family_condition b ν e := by
  intro a
  have h1 := h (Fin.append a 0)
  rw [Fin.sum_univ_add] at h1
  simp only [Fin.append_left, Fin.append_right, Pi.zero_apply, zero_smul, Finset.sum_const_zero,
    add_zero] at h1
  rw [h1]
  apply le_antisymm
  · apply Finset.sup_le
    intro i _
    induction i using Fin.addCases with
    | left i =>
      simp only [Fin.append_left]
      exact Finset.le_sup (f := fun j => b (a j)) (Finset.mem_univ i)
    | right i => simp
  · apply Finset.sup_le
    intro i _
    have := Finset.le_sup (f := fun j => b (Fin.append a 0 j)) (Finset.mem_univ (Fin.castAdd s i))
    simpa using this

theorem exists_interpolation_basis {r : ℕ} (U : Submodule Ω (Fin r → Ω)) :
    ∃ (s : ℕ) (u : Fin s → Fin r → Ω) (p : Fin s → Fin r), (∀ k, u k ∈ U) ∧
      (∀ x ∈ U, x = ∑ k, x (p k) • u k) ∧ ∀ k l, u k (p l) = if k = l then 1 else 0 := by
  classical
  obtain ⟨P, h_arg_8491, h_loc_1119⟩ : ∃ P : Finset (Fin r), (∀ y : Fin r → Ω, ∃ x ∈ U, ∀ j ∈ P, x j = y j) ∧
      ∀ Q : Finset (Fin r), (∀ y : Fin r → Ω, ∃ x ∈ U, ∀ j ∈ Q, x j = y j) → Q.card ≤ P.card := by
    have eva_108 : (Finset.univ.filter fun P : Finset (Fin r) =>
        ∀ y : Fin r → Ω, ∃ x ∈ U, ∀ j ∈ P, x j = y j).Nonempty :=
      ⟨∅, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun _ => ⟨0, U.zero_mem, by simp⟩⟩⟩
    obtain ⟨P, hP, hmax⟩ := Finset.exists_max_image _ Finset.card eva_108
    exact ⟨P, (Finset.mem_filter.mp hP).2,
      fun Q hQ => hmax Q (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hQ⟩)⟩
  have hinj : ∀ x ∈ U, (∀ j ∈ P, x j = 0) → x = 0 := by
    intro x hx hP
    by_contra eva_108
    obtain ⟨j, hj⟩ : ∃ j, x j ≠ 0 := by simpa using Function.ne_iff.mp eva_108
    have h_loc_1105 : j ∉ P := fun h => hj (hP j h)
    have hlo_168 : ∀ y : Fin r → Ω, ∃ z ∈ U, ∀ i ∈ insert j P, z i = y i := by
      intro y
      obtain ⟨z, hz, hzy⟩ := h_arg_8491 y
      refine ⟨z + ((y j - z j) / x j) • x, U.add_mem hz (U.smul_mem _ hx), ?_⟩
      intro i hi
      rcases Finset.mem_insert.mp hi with rfl | hi
      · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        rw [div_mul_cancel₀ _ hj]
        ring
      · simp [hzy i hi, hP i hi]
    have := h_loc_1119 _ hlo_168
    rw [Finset.card_insert_of_notMem h_loc_1105] at this
    omega
  let p : Fin P.card → Fin r := fun k => (P.equivFin.symm k).1
  have h_inj_65 : Function.Injective p := fun k l h => P.equivFin.symm.injective (Subtype.ext h)
  choose u hu height_linear_forms_le using fun k => h_arg_8491 (Pi.single (p k) 1)
  have h_loc_19121 : ∀ k l, u k (p l) = if k = l then 1 else 0 := by
    intro k l
    rw [height_linear_forms_le k (p l) (P.equivFin.symm l).2, Pi.single_apply]
    by_cases exists_compatible_local_transform : k = l
    · simp [exists_compatible_local_transform]
    · have hp : p l ≠ p k := fun h => exists_compatible_local_transform (h_inj_65 h).symm
      simp [exists_compatible_local_transform, hp]
  refine ⟨P.card, u, p, hu, fun x hx => ?_, h_loc_19121⟩
  have hy : x - ∑ k, x (p k) • u k ∈ U :=
    U.sub_mem hx (U.sum_mem fun k _ => U.smul_mem _ (hu k))
  refine (sub_eq_zero.mp (hinj _ hy fun j hj => ?_))
  obtain ⟨l, rfl⟩ : ∃ l, p l = j := ⟨P.equivFin ⟨j, hj⟩, by simp [p]⟩
  simp [Finset.sum_apply, h_loc_19121]

end Linear

variable {L Ω : Type} [Field L] [Field Ω] [Algebra L Ω] {t : Ω}

theorem uniform_extension_of_element (x : Ω) : uniform_extension_property (L := L) (t := t) fun b => b.1 x ≤ 1 := by
  classical
  by_cases hx : x = 0
  · exact ⟨1, one_ne_zero, fun b _ => by simp [hx]⟩
  · exact ⟨x, hx, fun b hb => hb.le⟩

theorem uniform_extension_finset_forall {ι : Type} [Fintype ι]
    (hA : ∀ p q : AbsoluteValueExtensionPoint L t → Prop, uniform_extension_property p → uniform_extension_property q → uniform_extension_property fun b => p b ∧ q b)
    {p : ι → AbsoluteValueExtensionPoint L t → Prop} (h : ∀ i, uniform_extension_property (p i)) : uniform_extension_property fun b => ∀ i, p i b := by
  classical
  have key : ∀ S : Finset ι, uniform_extension_property fun b => ∀ i ∈ S, p i b := by
    intro S
    induction S using Finset.induction_on with
    | empty => exact ⟨1, one_ne_zero, fun b _ i hi => absurd hi (Finset.notMem_empty i)⟩
    | insert j S hj ih =>
      obtain ⟨a, ha, h'⟩ := hA _ _ (h j) ih
      refine ⟨a, ha, fun b hb i hi => ?_⟩
      rcases Finset.mem_insert.mp hi with rfl | hi
      · exact (h' b hb).1
      · exact (h' b hb).2 i hi
  obtain ⟨a, ha, h'⟩ := key Finset.univ
  exact ⟨a, ha, fun b hb i => h' b hb i (Finset.mem_univ i)⟩

end w_arith.IntermediateFieldIndependence_2.ValuationOverField

namespace w_arith.IntermediateFieldIndependence_2

open ValuationOverField in
theorem valued_family_extension : common_valuation_specialization_condition := by
  intro hN hM L Ω _ _ _ t hB V V' V'' _ _ _ _ _ _ ν W W' hW hle
  classical
  refine ⟨fun b => ?_, ?_⟩
  · obtain ⟨r, s, e, e', hs, -, h_loc_1051⟩ := (hN Ω V V b.1).sub (ν b) W W' (hW.1 b) hle
    exact ⟨r, e, hs, valued_family_append_left h_loc_1051⟩
  obtain ⟨N, r, e, hlo_136, log_height_rat_cast_le_1, hae⟩ := hW.2
  have hML := hM L Ω t hB
  obtain ⟨s, u, p, hu, h_arg_7163, h_loc_19121⟩ := exists_interpolation_basis (W'.comap (Fintype.linearCombination Ω e))
  have hu' : ∀ k, ∑ j, u k j • e j ∈ W' := fun k => by
    simpa [Fintype.linearCombination_apply] using hu k
  obtain ⟨N', hNN', hmem, -⟩ :=
    hML.level N (Finset.univ.image fun integral_matrix_hypotheses_transfer : Fin s × Fin r => u integral_matrix_hypotheses_transfer.1 integral_matrix_hypotheses_transfer.2)
  have h_loc_11548 : ∀ k j, u k j ∈ N'.1 := fun k j =>
    hmem _ (Finset.mem_image.mpr ⟨(k, j), Finset.mem_univ _, rfl⟩)
  have hsum : ∀ a : Fin s → Ω, ∑ k, a k • ∑ j, u k j • e j = ∑ j, (∑ k, a k * u k j) • e j := by
    intro a
    simp only [Finset.smul_sum, smul_smul, Finset.sum_smul]
    exact Finset.sum_comm
  refine ⟨N', s, fun k => ∑ j, u k j • e j, ?_, ?_, ?_⟩
  · apply le_antisymm
    · rw [Submodule.span_le]
      rintro _ ⟨k, rfl⟩
      exact hu' k
    · intro y hy
      have h_loc_1835 : y ∈ Submodule.span Ω (Set.range e) := hlo_136 ▸ hle hy
      obtain ⟨x, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun Ω).mp h_loc_1835
      have hxU : x ∈ W'.comap (Fintype.linearCombination Ω e) := by
        simpa [Fintype.linearCombination_apply] using hy
      have hx : ∑ j, x j • e j = ∑ k, x (p k) • ∑ j, u k j • e j := by
        rw [hsum]
        conv_lhs => rw [h_arg_7163 x hxU]
        simp [Finset.sum_apply, smul_eq_mul]
      rw [hx]
      exact Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, rfl⟩)
  · intro γ b b' h_cont_63 a
    let γ₀ : Ω ≃ₐ[N.1] Ω := AlgEquiv.ofRingEquiv (f := γ.toRingEquiv)
      (fun x => γ.commutes ⟨x.1, hNN' x.2⟩)
    have h_loc_24428 : b.TranslatedFrame γ₀ b' := fun a => h_cont_63 a
    simp only [hsum]
    rw [log_height_rat_cast_le_1 γ₀ b b' h_loc_24428]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    congr 1
    have hfix : ∀ k, γ (u k j) = u k j := fun k => γ.commutes ⟨u k j, h_loc_11548 k j⟩
    have h_loc_18427 : ∀ x, γ₀ x = γ x := fun _ => rfl
    simp [h_loc_18427, map_sum, map_mul, hfix]
  · have h_loc_576 : uniform_extension_property (L := L) (t := t) fun b => ∀ integral_matrix_hypotheses_transfer : Fin s × Fin r, b.1 (u integral_matrix_hypotheses_transfer.1 integral_matrix_hypotheses_transfer.2) ≤ 1 :=
      uniform_extension_finset_forall hML.both fun integral_matrix_hypotheses_transfer => uniform_extension_of_element (u integral_matrix_hypotheses_transfer.1 integral_matrix_hypotheses_transfer.2)
    obtain ⟨c, hc0, hc⟩ := hML.both _ _ hae h_loc_576
    refine ⟨c, hc0, fun b hb a => ?_⟩
    obtain ⟨h_loc_1051, h_le_3549⟩ := hc b hb
    rw [hsum, h_loc_1051]
    apply le_antisymm
    · apply Finset.sup_le
      intro j _
      apply Valuation.map_sum_le
      intro k _
      rw [Valuation.map_mul]
      exact (mul_le_of_le_one_right (by positivity) (h_le_3549 (k, j))).trans
        (Finset.le_sup (f := fun l => b.1 (a l)) (Finset.mem_univ k))
    · apply Finset.sup_le
      intro k _
      have hk : ∑ l, a l * u l (p k) = a k := by simp [h_loc_19121]
      have := Finset.le_sup (f := fun j => b.1 (∑ l, a l * u l j)) (Finset.mem_univ (p k))
      simpa [hk] using this

end w_arith.IntermediateFieldIndependence_2
