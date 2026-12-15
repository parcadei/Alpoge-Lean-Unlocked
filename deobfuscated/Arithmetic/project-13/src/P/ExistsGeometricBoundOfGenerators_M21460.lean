module

public import P.LocalComponentLifting_M74226

@[expose] public section

open Filter Module Submodule
noncomputable section
namespace Ari_102.PrimeLocalAnalysis.Top
variable {p : ℕ} [Fact p.Prime]

abbrev GermExpressionBound (p : ℕ) [Fact p.Prime] := Submodule (ZMod p) (finite_coordinate_space p)
abbrev exists_branched_fibers_and_pullback (d : finite_coordinate_space p) : GermExpressionBound p := span (ZMod p) {d}
abbrev exists_geometric_bound_of_generators (p : ℕ) [Fact p.Prime] (s : Finset ℕ) : GermExpressionBound p := Finsupp.supported (ZMod p) (ZMod p) (s : Set ℕ)
abbrev A (p : ℕ) [Fact p.Prime] (n : ℕ) : GermExpressionBound p := exists_geometric_bound_of_generators p (Finset.range n)

theorem mem_coordinate_span_iff {s : Finset ℕ} {v : finite_coordinate_space p} : v ∈ exists_geometric_bound_of_generators p s ↔ ∀ i ∉ s, v i = 0 := by
  simp [Finsupp.mem_supported']
theorem mem_level_of_integral {n : ℕ} {v : finite_coordinate_space p} : v ∈ A p n ↔ ∀ i ≥ n, v i = 0 := by simp [mem_coordinate_span_iff]
theorem coordinate_functional_apply (i : ℕ) (v : finite_coordinate_space p) : indexed_coordinate_functional p i v = v i := rfl
instance (s : Finset ℕ) : FiniteDimensional (ZMod p) (exists_geometric_bound_of_generators p s) := by
  rw [exists_geometric_bound_of_generators, Finsupp.supported_eq_span_single]
  exact FiniteDimensional.span_of_finite _ (s.finite_toSet.image _)
theorem generator_span_empty : exists_geometric_bound_of_generators p ∅ = ⊥ := by simp [exists_geometric_bound_of_generators]
theorem generator_span_insert (i : ℕ) (s : Finset ℕ) : exists_geometric_bound_of_generators p (insert i s) = exists_branched_fibers_and_pullback (e p i) ⊔ exists_geometric_bound_of_generators p s := by
  rw [exists_geometric_bound_of_generators, exists_geometric_bound_of_generators, Finsupp.supported_eq_span_single, Finsupp.supported_eq_span_single, Finset.coe_insert,
    Set.image_insert_eq, span_insert]
  rfl
theorem generator_mem_iff {i : ℕ} {s : Finset ℕ} : e p i ∈ exists_geometric_bound_of_generators p s ↔ i ∈ s := by
  refine ⟨fun h => by_contra fun hi => ?_, fun h => mem_coordinate_span_iff.2 fun j hj => ?_⟩
  · simpa [e] using mem_coordinate_span_iff.1 h i hi
  · exact Finsupp.single_eq_of_ne (ne_of_mem_of_not_mem h hj).symm
theorem generator_span_inf_ker (s : Finset ℕ) (i : ℕ) : exists_geometric_bound_of_generators p s ⊓ LinearMap.ker (indexed_coordinate_functional p i) = exists_geometric_bound_of_generators p (s.erase i) := by
  ext v
  simp only [mem_inf, mem_coordinate_span_iff, LinearMap.mem_ker, coordinate_functional_apply, Finset.mem_erase]
  grind

theorem eventually_mem_coordinate_set (v : finite_coordinate_space p) : ∀ᶠ n in atTop, v ∈ A p n := by
  filter_upwards [eventually_gt_atTop (v.support.sup id)] with n hn
  refine mem_level_of_integral.2 fun i hi => by_contra fun h => ?_
  exact (Finset.le_sup (f := id) (Finsupp.mem_support_iff.2 h)).not_gt (hn.trans_le hi)
theorem eventually_contains_finite_subspace (B : GermExpressionBound p) [FiniteDimensional (ZMod p) B] : ∀ᶠ n in atTop, B ≤ A p n := by
  obtain ⟨s, rfl⟩ := (Submodule.fg_iff_finiteDimensional B).2 inferInstance
  filter_upwards [(eventually_all_finset s).2 fun v _ => eventually_mem_coordinate_set v] with n hn using span_le.2 hn

theorem finrank_sup_span_singleton_2 {B : GermExpressionBound p} [FiniteDimensional (ZMod p) B] {d : finite_coordinate_space p} (hd : d ∉ B) :
    (finrank (ZMod p) ↥(exists_branched_fibers_and_pullback d ⊔ B) : ℝ) = finrank (ZMod p) B + 1 := by
  have sum := finrank_sup_add_finrank_inf_eq (exists_branched_fibers_and_pullback d) B
  rw [(disjoint_span_singleton_of_notMem hd).symm.eq_bot, finrank_bot,
    finrank_span_singleton fun h : d = 0 => hd (h ▸ B.zero_mem)] at sum
  exact_mod_cast sum.trans (add_comm _ _)
theorem span_sup_inf_ker_eq {B : GermExpressionBound p} {d : finite_coordinate_space p} {φ : CommonFormallyEtaleHypersurfaceChart p} (hd : d ∈ B) (h : φ d ≠ 0) :
    exists_branched_fibers_and_pullback d ⊔ B ⊓ LinearMap.ker φ = B := by
  refine le_antisymm (sup_le ((span_singleton_le_iff_mem _ _).2 hd) inf_le_left) fun v wed_100 => ?_
  refine mem_sup.2 ⟨(φ v / φ d) • d, smul_mem _ _ (mem_span_singleton_self d), v - (φ v / φ d) • d,
    ⟨sub_mem wed_100 (smul_mem _ _ hd), ?_⟩, add_sub_cancel _ _⟩
  simp [h]
theorem finrank_inf_ker_add_one {B : GermExpressionBound p} [FiniteDimensional (ZMod p) B] {d : finite_coordinate_space p} {φ : CommonFormallyEtaleHypersurfaceChart p} (hd : d ∈ B) (h : φ d ≠ 0) :
    (finrank (ZMod p) B : ℝ) = finrank (ZMod p) ↥(B ⊓ LinearMap.ker φ) + 1 := by
  rw [← finrank_sup_span_singleton_2 (d := d) fun h' => h (mem_inf.1 h').2, span_sup_inf_ker_eq hd h]
theorem nonmembership_sup_symm {C : GermExpressionBound p} {u v : finite_coordinate_space p} (hu : u ∉ C) (wed_100 : v ∉ exists_branched_fibers_and_pullback u ⊔ C) : u ∉ exists_branched_fibers_and_pullback v ⊔ C := by
  intro h
  obtain ⟨_, hw, c, hc, e⟩ := mem_sup.1 h
  obtain ⟨r, rfl⟩ := mem_span_singleton.1 hw
  obtain rfl | hr := eq_or_ne r 0
  · exact hu (by simpa [← e] using hc)
  · refine wed_100 (((exists_branched_fibers_and_pullback u ⊔ C).smul_mem_iff hr).1 ?_)
    rw [eq_sub_of_add_eq e]
    exact sub_mem (mem_sup_left (mem_span_singleton_self u)) (mem_sup_right hc)
theorem subspace_induction {P : GermExpressionBound p → Prop} {C B : GermExpressionBound p} [FiniteDimensional (ZMod p) B] (le : C ≤ B) (base : P C)
    (step : ∀ D d, D ≤ B → d ∈ B → d ∉ D → P D → P (exists_branched_fibers_and_pullback d ⊔ D)) : P B := by
  classical
  obtain ⟨s, hs⟩ := (Submodule.fg_iff_finiteDimensional B).2 inferInstance
  have all : ∀ t : Finset (finite_coordinate_space p), (t : Set (finite_coordinate_space p)) ⊆ B → P (span (ZMod p) t ⊔ C) := fun t => by
    induction t using Finset.induction_on with
    | empty => simpa using base
    | insert d t _ ih =>
      intro sub
      rw [Finset.coe_insert, Set.insert_subset_iff] at sub
      rw [Finset.coe_insert, span_insert, sup_assoc]
      by_cases hd : d ∈ span (ZMod p) (t : Set (finite_coordinate_space p)) ⊔ C
      · rw [sup_eq_right.2 ((span_singleton_le_iff_mem _ _).2 hd)]
        exact ih sub.2
      · exact step _ d (sup_le (span_le.2 sub.2) le) sub.1 hd (ih sub.2)
  simpa only [hs, sup_eq_left.2 le] using all s (hs ▸ subset_span)

theorem exists_auxiliary_of_orbit_approximation {B : GermExpressionBound p} [FiniteDimensional (ZMod p) B] {d : finite_coordinate_space p} (hd : d ∉ B) :
    ∃ φ : CommonFormallyEtaleHypersurfaceChart p, etale_chart_condition p φ ∧ φ d = 1 ∧ ∀ v ∈ B, φ v = 0 := by
  obtain ⟨ψ, h₁, h₂⟩ := exists_dual_map_eq_bot_of_notMem hd inferInstance
  obtain ⟨n, hB, hn⟩ := ((eventually_contains_finite_subspace B).and (eventually_mem_coordinate_set d)).exists
  let φ : CommonFormallyEtaleHypersurfaceChart p := (ψ d)⁻¹ • ψ ∘ₗ (A p n).subtype ∘ₗ Finsupp.restrictDom _ _ (Finset.range n : Set ℕ)
  have on : ∀ v ∈ A p n, φ v = (ψ d)⁻¹ * ψ v := fun v wed_100 => by
    have : Finsupp.restrictDom (ZMod p) (ZMod p) (Finset.range n : Set ℕ) v = ⟨v, wed_100⟩ :=
      LinearMap.congr_fun (Finsupp.restrictDom_comp_subtype (R := ZMod p) (Finset.range n : Set ℕ)) ⟨v, wed_100⟩
    simp [φ, this]
  have one : φ d = 1 := by rw [on d hn, inv_mul_cancel₀ h₁]
  refine ⟨φ, ⟨fun h => by simp [h] at one, ?_⟩, one, fun v wed_100 => ?_⟩
  · filter_upwards [eventually_ge_atTop n] with m hm
    simp [φ, e, Finsupp.restrictDom_apply, Finsupp.filter_single_of_neg, hm]
  · rw [on v (hB wed_100), show ψ v = 0 from (mem_bot _).1 (h₂ ▸ mem_map_of_mem wed_100), mul_zero]
theorem exists_translate_dist_sq {B : GermExpressionBound p} [FiniteDimensional (ZMod p) B] {d : finite_coordinate_space p} (hd : d ∉ B) : ∃ g : residue_linear_subgroup p,
    g.1 (e p 0) = d ∧ ∀ᶠ n in atTop, ∀ v ∈ B.map (g⁻¹).1.toLinearMap, (residue_elementary_transform p 0 n).1 v = v := by
  obtain ⟨φ, hφ, h₁, h₂⟩ := exists_auxiliary_of_orbit_approximation hd
  obtain ⟨g, hg⟩ := residue_linear_subgroup.linear_independent_of_local_matrix ![d] ![φ] (by simpa using hφ) (by simpa using h₁)
  refine ⟨g, (hg 0).1, ?_⟩
  filter_upwards [eventually_contains_finite_subspace (B.map (g⁻¹).1.toLinearMap)] with n hn v wed_100
  have nonproportional_of_distinct_unit_residues : v n = 0 := mem_level_of_integral.1 (hn wed_100) n le_rfl
  have mab_100 : v 0 = 0 := by
    obtain ⟨w, hw, rfl⟩ := wed_100
    exact (LinearMap.congr_fun (hg 0).2 w).trans (h₂ w hw)
  ext i
  change v ((Equiv.swap 0 n).symm i) = v i
  rw [Equiv.symm_swap, Equiv.swap_apply_def]
  split_ifs <;> simp_all
theorem geodesic_functional_estimate {u v : finite_coordinate_space p} (wed_100 : v ≠ 0) (hu : u ∉ exists_branched_fibers_and_pullback v) :
    ∃ g : residue_linear_subgroup p, g.1 (e p 0) = u ∧ g.1 (e p 1) = v := by
  have ind : LinearIndependent (ZMod p) ![u, v] :=
    LinearIndependent.pair_symm_iff.1 ((LinearIndependent.pair_iff' wed_100).2 fun r h => hu (mem_span_singleton.2 ⟨r, h⟩))
  obtain ⟨φ, hφ, h⟩ := exists_separating_linear_forms _ ind
  obtain ⟨g, hg⟩ := residue_linear_subgroup.linear_independent_of_local_matrix _ φ hφ h
  exact ⟨g, (hg 0).1, (hg 1).1⟩

def trace_span_of_paired_scalars (B : GermExpressionBound p) : Subgroup (residue_linear_subgroup p) where
  carrier := {g | ∀ v, g.1 v ∈ B ↔ v ∈ B}
  mul_mem' hg hh v := (hg _).trans (hh v)
  one_mem' _ := Iff.rfl
  inv_mem' {g} hg v := by simpa using (hg ((g⁻¹).1 v)).symm
theorem eventually_mem_trace_span (g : residue_linear_subgroup p) : ∀ᶠ n in atTop, g ∈ trace_span_of_paired_scalars (A p n) := by
  obtain ⟨N, hN⟩ := eventually_atTop.1 (residue_linear_subgroup.eventually_fixed_coordinate_functional g)
  filter_upwards [eventually_ge_atTop N] with n hn v
  refine mem_level_of_integral.trans (.trans (forall₂_congr fun i hi => ?_) mem_level_of_integral.symm)
  have := LinearMap.congr_fun (hN i (hn.trans hi)) (g.1 v)
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply, coordinate_functional_apply] at this
  rw [this]
theorem inf_matrix_kernel_composition {B : GermExpressionBound p} {g : residue_linear_subgroup p} (hg : g ∈ trace_span_of_paired_scalars B) (φ : CommonFormallyEtaleHypersurfaceChart p) :
    (B ⊓ LinearMap.ker φ).map g.1.toLinearMap = B ⊓ LinearMap.ker (chart_action_reindex g φ) := by
  ext v
  obtain ⟨v, rfl⟩ := g.1.surjective v
  simp [hg v]
theorem map_eq_self_of_stabilizer {B : GermExpressionBound p} {g : residue_linear_subgroup p} (hg : g ∈ trace_span_of_paired_scalars B) : B.map g.1.toLinearMap = B := by
  simpa using inf_matrix_kernel_composition hg 0

end Ari_102.PrimeLocalAnalysis.Top
