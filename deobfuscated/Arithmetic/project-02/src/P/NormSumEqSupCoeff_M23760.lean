import P.CommonValuationCriteria_M26430

namespace w_arith.IntermediateFieldIndependence_2

open scoped NNReal

namespace ValuedSubmodule

variable {Ω V : Type} [Field Ω] [AddCommGroup V] [Module Ω V] {r s : ℕ}

theorem norm_sum_eq_sup_coeff {b : Valuation Ω ℝ≥0} {ν : V → ℝ≥0} {e : Fin r → V} {e' : Fin s → V}
    (h : valued_family_condition b ν (Fin.append e e')) (c : Fin r → Ω) (d : Fin s → Ω) :
    ν (∑ i, c i • e i + ∑ j, d j • e' j) =
      (Finset.univ.sup fun i => b (c i)) ⊔ Finset.univ.sup fun j => b (d j) := by
  have hsum : ∑ i, Fin.append c d i • Fin.append e e' i = ∑ i, c i • e i + ∑ j, d j • e' j := by
    simp [Fin.sum_univ_add]
  rw [← hsum, h (Fin.append c d)]
  apply le_antisymm
  · refine Finset.sup_le fun i _ => ?_
    induction i using Fin.addCases with
    | left i =>
      simpa using le_sup_of_le_left (Finset.le_sup (f := fun i => b (c i)) (Finset.mem_univ i))
    | right j =>
      simpa using le_sup_of_le_right (Finset.le_sup (f := fun j => b (d j)) (Finset.mem_univ j))
  · refine sup_le (Finset.sup_le fun i _ => ?_) (Finset.sup_le fun j _ => ?_)
    · simpa using Finset.le_sup (f := fun k => b (Fin.append c d k)) (Finset.mem_univ (Fin.castAdd s i))
    · simpa using Finset.le_sup (f := fun k => b (Fin.append c d k)) (Finset.mem_univ (Fin.natAdd r j))

end ValuedSubmodule

open ValuedSubmodule in
theorem valuation_restriction_to_submodule : valued_field_restriction_condition_1 := by
  intro hS Ω V V' _ _ _ _ _ b ν f W hW
  obtain ⟨r, s, e, e', lie_weight_generator, h_ne_zero_245, h_loc_1051⟩ := hS Ω V b ν W (W ⊓ LinearMap.ker f) hW inf_le_left
  have h_le_1624 : ∀ i, e i ∈ W ⊓ LinearMap.ker f := fun i => lie_weight_generator ▸ Submodule.subset_span ⟨i, rfl⟩
  have h_mem_2401 : ∀ j, e' j ∈ W := fun j => h_ne_zero_245 ▸ Submodule.subset_span ⟨Fin.natAdd r j, by simp⟩
  have hlo_136 : Submodule.span Ω (Set.range fun j => f (e' j)) = W.map f := by
    apply le_antisymm
    · rw [Submodule.span_le]
      rintro _ ⟨j, rfl⟩
      exact ⟨e' j, h_mem_2401 j, rfl⟩
    · rw [Submodule.map_le_iff_le_comap, ← h_ne_zero_245, Submodule.span_le]
      rintro _ ⟨i, rfl⟩
      induction i using Fin.addCases with
      | left i =>
        have h0 : f (e i) = 0 := LinearMap.mem_ker.1 (Submodule.mem_inf.1 (h_le_1624 i)).2
        simp [h0]
      | right j =>
        simpa using Submodule.subset_span (R := Ω) (s := Set.range fun j => f (e' j)) ⟨j, rfl⟩
  have hlo_102 : ∀ a : Fin s → Ω, ∑ j, a j • e' j ∈ W ∧ f (∑ j, a j • e' j) = ∑ j, a j • f (e' j) ∧
      ν (∑ j, a j • e' j) = exists_factor_cyclic_quotient ν f W (∑ j, a j • f (e' j)) ∧
      ν (∑ j, a j • e' j) = Finset.univ.sup fun j => b (a j) := by
    intro a
    have h_mem_1225 : ∑ j, a j • e' j ∈ W := Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (h_mem_2401 j)
    have h_ne_zero_139 : f (∑ j, a j • e' j) = ∑ j, a j • f (e' j) := by simp
    have hnorm : ν (∑ j, a j • e' j) = Finset.univ.sup fun j => b (a j) := by
      simpa using norm_sum_eq_sup_coeff h_loc_1051 (fun _ => 0) a
    refine ⟨h_mem_1225, h_ne_zero_139, ?_, hnorm⟩
    symm
    refine IsLeast.csInf_eq ⟨⟨_, h_mem_1225, h_ne_zero_139, rfl⟩, ?_⟩
    rintro _ ⟨v, h_le_18, hfv, rfl⟩
    have hmem : v - ∑ j, a j • e' j ∈ W ⊓ LinearMap.ker f :=
      ⟨Submodule.sub_mem _ h_le_18 h_mem_1225, by simp only [SetLike.mem_coe, LinearMap.mem_ker, map_sub, hfv, h_ne_zero_139, sub_self]⟩
    rw [← lie_weight_generator] at hmem
    obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun Ω).1 hmem
    have wed_100 : v = ∑ i, c i • e i + ∑ j, a j • e' j := by rw [hc, sub_add_cancel]
    rw [wed_100, norm_sum_eq_sup_coeff h_loc_1051, hnorm]
    exact le_sup_right
  refine ⟨⟨s, fun j => f (e' j), hlo_136, fun a => ?_⟩, fun y hy => ?_⟩
  · obtain ⟨-, -, h1, h2⟩ := hlo_102 a
    rw [← h1, h2]
  · rw [← hlo_136] at hy
    obtain ⟨a, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun Ω).1 hy
    obtain ⟨hW', hf, h1, -⟩ := hlo_102 a
    exact ⟨_, hW', hf, h1⟩

end w_arith.IntermediateFieldIndependence_2
