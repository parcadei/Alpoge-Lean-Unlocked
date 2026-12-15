import P.ExistsLtwoCoordinate_M06392

noncomputable section

namespace w_arith.IntermediateFieldIndependence_2.Pair

open Module IntermediateField IntermediateFieldValuation_3
open scoped NNReal

theorem valuation_restriction_criterion_3 : valued_field_lifting_condition := by
  intro hA hG h_le_3895 h_loc_2340 h_arg_4026 h_loc_20694 h_arg_8401 L Ω _ _ _ t hB N σ V V' _ _ _ _ r j ν ν' e hT hH
  have hM := hA.mean L Ω t hB
  have hD := hA.degree L Ω t hB (V × V') (Fin r → Ω) (Fin r → Ω)
  obtain ⟨h_inj_21, -⟩ := h_arg_4026 L Ω t hB N σ V V' r j ν ν' e hT
  have h_loc_1658 := h_loc_20694 L Ω t hB N σ V V' r j ν ν' e hT
  have h_loc_20603 := h_arg_8401 L Ω t hB N σ V V' r j ν ν' e hT
  obtain ⟨C, hC⟩ := exists_ltwo_coordinate hT.ind
  obtain ⟨C', h_loc_24617⟩ := exists_ltwo_coordinate h_inj_21
  have hC' : ∀ a : Fin r → Ω, C' (∑ i, a i • j (e i)) = a := h_loc_24617
  set f : V × V' →ₗ[Ω] (Fin r → Ω) := C ∘ₗ LinearMap.fst Ω V V' - C' ∘ₗ LinearMap.snd Ω V V' with hf
  have h_loc_3311 : ∀ p, f p = C p.1 - C' p.2 := fun p => rfl
  have h_loc_12020 : ∀ a : Fin r → Ω, ∑ i, a i • e i ∈ Submodule.span Ω (Set.range e) := fun a =>
    Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  have h_mem_2363 : ∀ a : Fin r → Ω, ∑ i, a i • j (e i) ∈ Submodule.span Ω (Set.range (j ∘ e)) := fun a =>
    Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  have h_mem_1793 : ∀ a : Fin r → Ω,
      ∑ i, a i • (e i, j (e i)) ∈ Submodule.span Ω (Set.range fun i => (e i, j (e i))) := fun a =>
    Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  have h_loc_16875 : both Ω j e ⊓ LinearMap.ker f = Submodule.span Ω (Set.range fun i => (e i, j (e i))) := by
    apply le_antisymm
    · rintro p ⟨hp, hk⟩
      obtain ⟨h1, h2⟩ := Submodule.mem_prod.mp hp
      obtain ⟨a, ha⟩ := (Submodule.mem_span_range_iff_exists_fun Ω).mp h1
      obtain ⟨a', ha'⟩ := (Submodule.mem_span_range_iff_exists_fun Ω).mp h2
      simp only [Function.comp_apply] at ha'
      have hk' : f p = 0 := LinearMap.mem_ker.mp hk
      rw [h_loc_3311, ← ha, ← ha', hC, hC', sub_eq_zero] at hk'
      have hp' : p = ∑ i, a i • (e i, j (e i)) := by
        rw [sum_smul_pair]
        exact Prod.ext ha.symm (by rw [hk', ha'])
      rw [hp']
      exact h_mem_1793 a
    · intro p hp
      obtain ⟨a, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun Ω).mp hp
      rw [sum_smul_pair]
      refine Submodule.mem_inf.mpr ⟨Submodule.mem_prod.mpr ⟨h_loc_12020 a, h_mem_2363 a⟩, LinearMap.mem_ker.mpr ?_⟩
      rw [h_loc_3311, hC, hC', sub_self]
  have h_loc_20842 : Submodule.span Ω (Set.range fun i => (e i, j (e i))) ≤ both Ω j e := h_loc_16875 ▸ inf_le_left
  refine ⟨?_, ?_⟩
  · have hsurj : (both Ω j e).map f = ⊤ := by
      rw [eq_top_iff]
      intro y _
      refine Submodule.mem_map.mpr ⟨(∑ i, y i • e i, 0),
        Submodule.mem_prod.mpr ⟨h_loc_12020 y, Submodule.zero_mem _⟩, ?_⟩
      rw [h_loc_3311, hC, map_zero, sub_zero]
    have residue_injective_outside_exception : (fun b => eta_100 (extension_weight N σ b)) = extension_weight_1 N σ := funext fun b => log_weight_eq_extension_weight b
    have hle := hD.map_le (paired_coordinate_norm N σ j ν ν' e) (fun b x => valued_linear_size b.1 x) f (both Ω j e)
      (fun b => extension_weight N σ b) h_loc_20603.1 (by rw [hsurj]; exact bounded_subspace_linear_size)
      (fun b => extension_factor_pos b) (by rw [residue_injective_outside_exception]; exact (h_le_3895 L Ω t hB N).1 σ hT.mat_109)
      (fun b v wed_100 => filtered_semilinear_norm_comparison hM hG hT hH hC hC' b (h_loc_1658 b).1 v wed_100)
    rw [hsurj, valued_linear_size_top hA hB, finrank_top, Module.finrank_fin_fun, h_loc_16875, residue_injective_outside_exception, h_loc_20603.2.1] at hle
    linarith
  · intro W' hW'
    have h_le_6269 : W' ≤ both Ω j e := hW'.trans h_loc_20842
    have h_loc_11894 := (h_loc_2340 L Ω t hB (V × V') (paired_coordinate_norm N σ j ν ν' e) W' (hD.sub _ _ _ h_loc_20603.1 h_le_6269)).2.2.1 0 ?_
    · simpa using h_loc_11894
    intro v wed_100 eva_108
    have hvb := h_le_6269 wed_100
    obtain ⟨a, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun Ω).mp (hW' wed_100)
    obtain ⟨k, hk⟩ : ∃ k, a k ≠ 0 := by
      by_contra hc
      apply eva_108
      simp [not_exists] at hc
      simp [hc]
    have h_loc_17868 := (hD.line (paired_coordinate_norm N σ j ν ν' e) (both Ω j e) _ h_loc_20603.1 hvb eva_108).1
    have height_bound_prod := hM.product (a k) hk
    refine (hM.valuation_extension_condition_77.mono hM.both h_loc_17868 height_bound_prod.1 fun b => ?_).trans_eq height_bound_prod.2
    refine fin_104 (pos_iff_ne_zero.mpr ((Valuation.ne_zero_iff _).mpr hk)) ?_
    calc b.1 (a k) ≤ ν b (∑ l, a l • e l) := hH b a k
      _ = ν b (∑ i, a i • (e i, j (e i))).1 := by rw [sum_smul_pair]
      _ ≤ ν b (∑ i, a i • (e i, j (e i))).1 ⊔ ν' b (∑ i, a i • (e i, j (e i))).2 := le_sup_left
      _ ≤ paired_coordinate_norm N σ j ν ν' e b (∑ i, a i • (e i, j (e i))) := ((h_loc_1658 b).2.2.2 _ hvb).1

end w_arith.IntermediateFieldIndependence_2.Pair
