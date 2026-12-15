module

public import P.LocalComponentLifting_M74226

@[expose] public section

noncomputable section
namespace Ari_102.PrimeLocalAnalysis.PrimeMeasureBounds_6
variable {p : ℕ} [Fact p.Prime] {L : Type} {ι ι' : ℕ ↪ ℕ}

theorem exists_reduction_factorization {V : Type} [AddCommGroup V] [Module (ZMod p) V] {f g : finite_coordinate_space p →ₗ[ZMod p] V}
    (h : ∀ n, f (e p n) = g (e p n)) : f = g := Finsupp.lhom_ext' fun n => LinearMap.ext_ring (h n)

theorem reindexed_chart_zero_off_range (φ : CommonFormallyEtaleHypersurfaceChart p) {n : ℕ} (h : n ∉ Set.range ι) : chart_condition_reindex ι φ (e p n) = 0 := by
  have : Finsupp.lcomapDomain (M := ZMod p) (R := ZMod p) ι ι.injective (e p n) = 0 := by
    ext m
    exact Finsupp.single_eq_of_ne fun e => h ⟨m, e⟩
  rw [chart_condition_reindex, LinearMap.comp_apply, this, map_zero]

theorem chart_reindex_disjoint_eq_zero (h : Disjoint (Set.range ι) (Set.range ι')) (φ : CommonFormallyEtaleHypersurfaceChart p) (v : finite_coordinate_space p) :
    chart_condition_reindex ι φ (rescale_invariant_form ι' v) = 0 :=
  LinearMap.congr_fun (f := chart_condition_reindex ι φ ∘ₗ rescale_invariant_form ι') (g := 0) (exists_reduction_factorization fun n => by
    rw [LinearMap.comp_apply, reindex_basis]
    exact reindexed_chart_zero_off_range φ (Set.disjoint_right.1 h ⟨n, rfl⟩)) v

theorem rescale_invariant_form_ne_zero {v : finite_coordinate_space p} (h : v ≠ 0) : rescale_invariant_form ι v ≠ 0 := fun e => h (up_injective_1 ι (e.trans (map_zero _).symm))

theorem action_fixes_extended_vector {g : residue_linear_subgroup p} (h : ∀ n, g.1 (e p (ι n)) = e p (ι n)) (v : finite_coordinate_space p) : g.1 (rescale_invariant_form ι v) = rescale_invariant_form ι v :=
  LinearMap.congr_fun (f := g.1.toLinearMap ∘ₗ rescale_invariant_form ι) (g := rescale_invariant_form ι) (exists_reduction_factorization fun n => by simpa using h n) v

def residue_action_compatible (t : L → ℕ ↪ ℕ) (s : Finset L) (δ : residue_linear_subgroup p →* residue_linear_subgroup p) : Prop := ∀ g,
  (∀ l ∈ s, ∀ v, (δ g).1 (rescale_invariant_form (t l) v) = rescale_invariant_form (t l) (g.1 v)) ∧
    ∀ n, (∀ l ∈ s, n ∉ Set.range (t l)) → (δ g).1 (e p n) = e p n

abbrev quadruple_pair_condition (t : L → ℕ ↪ ℕ) : Prop := Pairwise fun a b => Disjoint (Set.range (t a)) (Set.range (t b))

theorem exists_weighted_local_family {t : L → ℕ ↪ ℕ} (ht : quadruple_pair_condition t) (s : Finset L) : ∃ δ : residue_linear_subgroup p →* residue_linear_subgroup p, residue_action_compatible t s δ := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨1, fun g => ⟨by simp, fun _ _ => rfl⟩⟩
  | insert a s ha ih =>
    obtain ⟨δ, hδ⟩ := ih
    have ne : ∀ l ∈ s, a ≠ l := fun l hl e => ha (e ▸ hl)
    have new : ∀ g v, (δ g).1 (rescale_invariant_form (t a) v) = rescale_invariant_form (t a) v := fun g => action_fixes_extended_vector fun n =>
      (hδ g).2 _ fun l hl => Set.disjoint_left.1 (ht (ne l hl)) ⟨n, rfl⟩
    have padic_complex_valuation_partial_deriv : ∀ g, ∀ l ∈ s, ∀ v, (exists_reindex_transcendence_basis p (t a) g).1 (rescale_invariant_form (t l) v) = rescale_invariant_form (t l) v := fun g l hl => action_fixes_extended_vector fun n =>
      reindex_fixes_basis_outside_range _ g (Set.disjoint_right.1 (ht (ne l hl)) ⟨n, rfl⟩)
    have comm : ∀ g h, Commute (exists_reindex_transcendence_basis p (t a) g) (δ h) := fun g h =>
      Subtype.ext (LinearEquiv.toLinearMap_injective (exists_reduction_factorization fun n => by
        change (exists_reindex_transcendence_basis p (t a) g).1 ((δ h).1 _) = (δ h).1 ((exists_reindex_transcendence_basis p (t a) g).1 _)
        by_cases h₁ : n ∈ Set.range (t a)
        · obtain ⟨m, rfl⟩ := h₁
          rw [← reindex_basis, new, reindex_apply_rescale, new]
        by_cases h₂ : ∃ l ∈ s, n ∈ Set.range (t l)
        · obtain ⟨l, hl, m, rfl⟩ := h₂
          rw [← reindex_basis, (hδ h).1 l hl, padic_complex_valuation_partial_deriv g l hl, padic_complex_valuation_partial_deriv g l hl, (hδ h).1 l hl]
        · have := (hδ h).2 n (by simpa using h₂)
          rw [this, reindex_fixes_basis_outside_range _ g h₁, this]))
    refine ⟨MonoidHom.mk' (fun g => exists_reindex_transcendence_basis p (t a) g * δ g) fun g h => ?_, fun g => ⟨fun l hl v => ?_, fun n hn => ?_⟩⟩
    · rw [map_mul, map_mul, (comm h g).mul_mul_mul_comm]
    · change (exists_reindex_transcendence_basis p (t a) g).1 ((δ g).1 _) = _
      rcases Finset.mem_insert.1 hl with rfl | hl
      · rw [new, reindex_apply_rescale]
      · rw [(hδ g).1 l hl, padic_complex_valuation_partial_deriv g l hl]
    · change (exists_reindex_transcendence_basis p (t a) g).1 ((δ g).1 _) = _
      rw [(hδ g).2 n fun l hl => hn l (Finset.mem_insert_of_mem hl), reindex_fixes_basis_outside_range _ g (hn a (Finset.mem_insert_self a s))]

theorem residue_action_compatible.chart_action_reindex [Fintype L] {t : L → ℕ ↪ ℕ} (ht : quadruple_pair_condition t) {δ : residue_linear_subgroup p →* residue_linear_subgroup p} (h : residue_action_compatible t Finset.univ δ)
    (g : residue_linear_subgroup p) (l : L) (φ : CommonFormallyEtaleHypersurfaceChart p) : chart_action_reindex (δ g) (chart_condition_reindex (t l) φ) = chart_condition_reindex (t l) (chart_action_reindex g φ) := exists_reduction_factorization fun n => by
  have inv : ∀ v, (δ g).1.symm v = (δ g⁻¹).1 v := fun v => by rw [map_inv]; rfl
  change chart_condition_reindex (t l) φ ((δ g).1.symm _) = _
  rw [inv]
  by_cases h₁ : ∃ l', n ∈ Set.range (t l')
  · obtain ⟨l', m, rfl⟩ := h₁
    rw [← reindex_basis, (h g⁻¹).1 l' (Finset.mem_univ _)]
    rcases eq_or_ne l l' with rfl | ne
    · rw [reindex_chart_apply, reindex_chart_apply]; rfl
    · rw [chart_reindex_disjoint_eq_zero (ht ne), chart_reindex_disjoint_eq_zero (ht ne)]
  · rw [(h g⁻¹).2 n fun l' _ h' => h₁ ⟨l', h'⟩, reindexed_chart_zero_off_range _ fun h' => h₁ ⟨l, h'⟩,
      reindexed_chart_zero_off_range _ fun h' => h₁ ⟨l, h'⟩]

end Ari_102.PrimeLocalAnalysis.PrimeMeasureBounds_6
