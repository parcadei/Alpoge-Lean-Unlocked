module

public import P.LocalComponentLifting_M74226

@[expose] public section

open Filter Module Submodule
noncomputable section
namespace Ari_102.PrimeLocalAnalysis.Top
variable {p : ℕ} [Fact p.Prime]

abbrev GermExpressionBound (p : ℕ) [Fact p.Prime] := Submodule (ZMod p) (finite_coordinate_space p)
abbrev exists_branched_fibers_and_pullback (d : finite_coordinate_space p) : GermExpressionBound p := span (ZMod p) {d}
abbrev exists_geometric_bound_of_generators (p : ℕ) [Fact p.Prime] (s : Finset ℕ) : GermExpressionBound p :=
  Finsupp.supported (ZMod p) (ZMod p) (s : Set ℕ)
abbrev A (p : ℕ) [Fact p.Prime] (n : ℕ) : GermExpressionBound p := exists_geometric_bound_of_generators p (Finset.range n)

theorem mem_coordinate_span_iff {s : Finset ℕ} {v : finite_coordinate_space p} : v ∈ exists_geometric_bound_of_generators p s ↔ ∀ i ∉ s, v i = 0 :=
  Finsupp.mem_supported' _ _
theorem mem_level_of_integral {n : ℕ} {v : finite_coordinate_space p} : v ∈ A p n ↔ ∀ i ≥ n, v i = 0 := by simp [mem_coordinate_span_iff]
theorem coordinate_functional_apply (i : ℕ) (v : finite_coordinate_space p) : indexed_coordinate_functional p i v = v i := rfl
instance (s : Finset ℕ) : FiniteDimensional (ZMod p) (exists_geometric_bound_of_generators p s) := by
  rw [exists_geometric_bound_of_generators, Finsupp.supported_eq_span_single]
  exact FiniteDimensional.span_of_finite _ (s.finite_toSet.image _)
theorem generator_span_empty : exists_geometric_bound_of_generators p ∅ = ⊥ := by rw [exists_geometric_bound_of_generators, Finset.coe_empty, Finsupp.supported_empty]
theorem generator_span_insert (i : ℕ) (s : Finset ℕ) :
    exists_geometric_bound_of_generators p (insert i s) = exists_branched_fibers_and_pullback (e p i) ⊔ exists_geometric_bound_of_generators p s := by
  rw [exists_geometric_bound_of_generators, exists_geometric_bound_of_generators, Finset.coe_insert, Set.insert_eq, Finsupp.supported_union]
  congr 1
  rw [Finsupp.supported_eq_span_single, Set.image_singleton]
  rfl
theorem generator_mem_iff {i : ℕ} {s : Finset ℕ} : e p i ∈ exists_geometric_bound_of_generators p s ↔ i ∈ s := by
  simp [mem_coordinate_span_iff, e, Finsupp.single_apply]; grind
theorem generator_span_inf_ker (s : Finset ℕ) (i : ℕ) :
    exists_geometric_bound_of_generators p s ⊓ LinearMap.ker (indexed_coordinate_functional p i) = exists_geometric_bound_of_generators p (s.erase i) := by
  ext v; simp [mem_coordinate_span_iff, coordinate_functional_apply]; grind
theorem eventually_mem_coordinate_set (v : finite_coordinate_space p) : ∀ᶠ n in atTop, v ∈ A p n :=
  ((eventually_all_finset v.support).2 fun i _ => eventually_gt_atTop i).mono fun _ hn =>
    mem_level_of_integral.2 fun i hi => by_contra fun h => (hn i (Finsupp.mem_support_iff.2 h)).not_ge hi
theorem eventually_contains_finite_subspace (B : GermExpressionBound p) [FiniteDimensional (ZMod p) B] : ∀ᶠ n in atTop, B ≤ A p n := by
  obtain ⟨S, hS⟩ := Module.Finite.iff_fg.1 ‹FiniteDimensional (ZMod p) B›
  filter_upwards [(eventually_all_finset S).2 fun v _ => eventually_mem_coordinate_set v] with n hn
  exact hS ▸ span_le.2 fun v wed_100 => hn v wed_100

theorem finrank_sup_span_singleton_2 {B : GermExpressionBound p} [FiniteDimensional (ZMod p) B] {d : finite_coordinate_space p} (hd : d ∉ B) :
    (finrank (ZMod p) ↥(exists_branched_fibers_and_pullback d ⊔ B) : ℝ) = finrank (ZMod p) B + 1 := by
  have h0 : d ≠ 0 := fun h => hd (h ▸ B.zero_mem)
  have := Submodule.finrank_sup_add_finrank_inf_eq (exists_branched_fibers_and_pullback d) B
  rw [disjoint_iff.1 ((disjoint_span_singleton' h0).2 hd).symm, finrank_bot,
    finrank_span_singleton h0] at this
  norm_cast; omega
theorem span_sup_inf_ker_eq {B : GermExpressionBound p} {d : finite_coordinate_space p} {φ : CommonFormallyEtaleHypersurfaceChart p} (hd : d ∈ B) (h : φ d ≠ 0) :
    exists_branched_fibers_and_pullback d ⊔ B ⊓ LinearMap.ker φ = B := by
  refine le_antisymm (sup_le ((span_singleton_le_iff_mem _ _).2 hd) inf_le_left) fun v wed_100 => ?_
  have hw : v - (φ v / φ d) • d ∈ B ⊓ LinearMap.ker φ :=
    mem_inf.2 ⟨B.sub_mem wed_100 (B.smul_mem _ hd), by simp [div_mul_cancel₀ _ h]⟩
  simpa using add_mem (mem_sup_left (smul_mem _ (φ v / φ d) (mem_span_singleton_self d)))
    (mem_sup_right hw)
theorem finrank_inf_ker_add_one {B : GermExpressionBound p} [FiniteDimensional (ZMod p) B] {d : finite_coordinate_space p} {φ : CommonFormallyEtaleHypersurfaceChart p}
    (hd : d ∈ B) (h : φ d ≠ 0) :
    (finrank (ZMod p) B : ℝ) = finrank (ZMod p) ↥(B ⊓ LinearMap.ker φ) + 1 := by
  have := finrank_sup_span_singleton_2 (B := B ⊓ LinearMap.ker φ) (d := d) fun h' => h (mem_inf.1 h').2
  rwa [span_sup_inf_ker_eq hd h] at this
theorem nonmembership_sup_symm {C : GermExpressionBound p} {u v : finite_coordinate_space p} (hu : u ∉ C) (wed_100 : v ∉ exists_branched_fibers_and_pullback u ⊔ C) :
    u ∉ exists_branched_fibers_and_pullback v ⊔ C := fun h => wed_100 <| by
  have key (w : finite_coordinate_space p) : exists_branched_fibers_and_pullback w ⊔ C = span (ZMod p) (insert w (C : Set (finite_coordinate_space p))) := by
    rw [span_insert, span_eq]
  rw [key] at h ⊢
  exact mem_span_insert_exchange h (by rwa [span_eq])
theorem subspace_induction {P : GermExpressionBound p → Prop} {C B : GermExpressionBound p} [FiniteDimensional (ZMod p) B] (le : C ≤ B)
    (base : P C) (step : ∀ D d, D ≤ B → d ∈ B → d ∉ D → P D → P (exists_branched_fibers_and_pullback d ⊔ D)) : P B := by
  suffices H : ∀ n D, D ≤ B → P D → finrank (ZMod p) B - finrank (ZMod p) D = n → P B from
    H _ C le base rfl
  intro n
  induction n with
  | zero => exact fun D hD hP hn => eq_of_le_of_finrank_le hD (by omega) ▸ hP
  | succ n ih =>
    intro D hD hP hn
    have := finiteDimensional_of_le hD
    obtain ⟨d, h_loc_15222, h_loc_20489⟩ := SetLike.exists_of_lt (lt_of_le_of_ne hD fun h => by subst h; omega)
    have hle := sup_le ((span_singleton_le_iff_mem _ _).2 h_loc_15222) hD
    have h2 := finrank_sup_span_singleton_2 h_loc_20489
    norm_cast at h2
    have h3 : finrank (ZMod p) ↥(exists_branched_fibers_and_pullback d ⊔ D) ≤ finrank (ZMod p) B := finrank_mono hle
    exact ih _ hle (step D d hD h_loc_15222 h_loc_20489 hP) (by rw [h2] at h3 ⊢; omega)

theorem exists_auxiliary_of_orbit_approximation {B : GermExpressionBound p} [FiniteDimensional (ZMod p) B] {d : finite_coordinate_space p} (hd : d ∉ B) :
    ∃ φ : CommonFormallyEtaleHypersurfaceChart p, etale_chart_condition p φ ∧ φ d = 1 ∧ ∀ v ∈ B, φ v = 0 := by
  let b := Module.finBasis (ZMod p) B
  have hlo_136 : span (ZMod p) (Set.range fun i => (b i : finite_coordinate_space p)) = B := by
    have := congrArg (Submodule.map B.subtype) b.span_eq
    rwa [map_span, ← Set.range_comp, Submodule.map_top, range_subtype] at this
  have hw : LinearIndependent (ZMod p) (Fin.cons d fun i => (b i : finite_coordinate_space p) :
      Fin (finrank (ZMod p) B + 1) → finite_coordinate_space p) :=
    linearIndependent_finCons.2 ⟨b.linearIndependent.map' B.subtype B.ker_subtype, by rwa [hlo_136]⟩
  obtain ⟨φ, hφ, h⟩ := exists_separating_linear_forms _ hw
  have hB : span (ZMod p) (Set.range fun i => (b i : finite_coordinate_space p)) ≤ LinearMap.ker (φ 0) :=
    span_le.2 <| by rintro _ ⟨i, rfl⟩; simpa [(Fin.succ_ne_zero i).symm] using h 0 i.succ
  exact ⟨φ 0, hφ 0, by simpa using h 0 0, fun v wed_100 => hB (by rwa [hlo_136])⟩
theorem exists_translate_dist_sq {B : GermExpressionBound p} [FiniteDimensional (ZMod p) B] {d : finite_coordinate_space p} (hd : d ∉ B) :
    ∃ g : residue_linear_subgroup p, g.1 (e p 0) = d ∧
      ∀ᶠ n in atTop, ∀ v ∈ B.map (g⁻¹).1.toLinearMap, (residue_elementary_transform p 0 n).1 v = v := by
  obtain ⟨φ, hφ, h_diff_31, h_ne_zero_686⟩ := exists_auxiliary_of_orbit_approximation hd
  obtain ⟨g, hg⟩ := residue_linear_subgroup.linear_independent_of_local_matrix ![d] ![φ] (by simpa using hφ) (by simpa using h_diff_31)
  simp at hg
  refine ⟨g, hg.1, ?_⟩
  filter_upwards [eventually_contains_finite_subspace (B.map (g⁻¹).1.toLinearMap)] with n hn v wed_100
  have height_cons_one_le_sum : v 0 = 0 := by
    obtain ⟨w, hw, rfl⟩ := mem_map.1 wed_100
    exact (hg.2 ▸ h_ne_zero_686 w hw : chart_action_reindex g (indexed_coordinate_functional p 0) w = 0)
  have h_loc_21870 : v n = 0 := mem_level_of_integral.1 (hn wed_100) n le_rfl
  ext j; simp [residue_elementary_transform, residue_action_of_fin_perm, Equiv.swap_apply_def]; grind
theorem geodesic_functional_estimate {u v : finite_coordinate_space p} (wed_100 : v ≠ 0) (hu : u ∉ exists_branched_fibers_and_pullback v) :
    ∃ g : residue_linear_subgroup p, g.1 (e p 0) = u ∧ g.1 (e p 1) = v := by
  obtain ⟨φ, hφ, h_loc_16134⟩ := exists_separating_linear_forms ![u, v] <| linearIndependent_fin2.2 ⟨by simpa using wed_100,
    fun a h => hu (by simp at h; exact h ▸ smul_mem _ a (mem_span_singleton_self v))⟩
  obtain ⟨g, hg⟩ := residue_linear_subgroup.linear_independent_of_local_matrix _ φ hφ h_loc_16134
  simp [Fin.forall_fin_two] at hg
  exact ⟨g, hg.1.1, hg.2.1⟩

def trace_span_of_paired_scalars (B : GermExpressionBound p) : Subgroup (residue_linear_subgroup p) where
  carrier := {g | ∀ v, g.1 v ∈ B ↔ v ∈ B}
  mul_mem' hg hh v := (hg _).trans (hh v)
  one_mem' _ := Iff.rfl
  inv_mem' {g} hg v := by simpa using (hg ((g⁻¹).1 v)).symm
private theorem eventually_le_comap (g : residue_linear_subgroup p) :
    ∀ᶠ n in atTop, A p n ≤ (A p n).comap g.1.toLinearMap := by
  obtain ⟨N, hN⟩ := eventually_atTop.1 (show ∀ᶠ n in atTop, g.1 (e p n) = e p n from g.2)
  filter_upwards [eventually_contains_finite_subspace ((A p N).map g.1.toLinearMap)] with n hn
  conv_lhs => rw [A, exists_geometric_bound_of_generators, Finsupp.supported_eq_span_single]
  refine span_le.2 ?_
  rintro _ ⟨i, hi, rfl⟩
  show g.1 (e p i) ∈ A p n
  rcases lt_or_ge i N with nonnegative_scale_3 | nonnegative_scale_3
  · exact hn (mem_map_of_mem (generator_mem_iff.2 (Finset.mem_range.2 nonnegative_scale_3)))
  · rw [hN i nonnegative_scale_3]; exact generator_mem_iff.2 hi
theorem eventually_mem_trace_span (g : residue_linear_subgroup p) : ∀ᶠ n in atTop, g ∈ trace_span_of_paired_scalars (A p n) := by
  filter_upwards [eventually_le_comap g, eventually_le_comap g⁻¹] with n h₁ h₂
  exact fun v => ⟨fun wed_100 => g.1.symm_apply_apply v ▸ h₂ wed_100, fun wed_100 => h₁ wed_100⟩
theorem map_eq_self_of_stabilizer {B : GermExpressionBound p} {g : residue_linear_subgroup p} (hg : g ∈ trace_span_of_paired_scalars B) : B.map g.1.toLinearMap = B :=
  le_antisymm (map_le_iff_le_comap.2 fun v => (hg v).2) fun v wed_100 =>
    mem_map.2 ⟨g.1.symm v, (hg _).1 (by simpa using wed_100), by simp⟩
theorem inf_matrix_kernel_composition {B : GermExpressionBound p} {g : residue_linear_subgroup p} (hg : g ∈ trace_span_of_paired_scalars B) (φ : CommonFormallyEtaleHypersurfaceChart p) :
    (B ⊓ LinearMap.ker φ).map g.1.toLinearMap = B ⊓ LinearMap.ker (chart_action_reindex g φ) := by
  rw [map_inf _ g.1.injective, map_eq_self_of_stabilizer hg, map_equiv_eq_comap_symm, chart_action_reindex, LinearMap.ker_comp]

end Ari_102.PrimeLocalAnalysis.Top
