module

public import P.LocalComponentLifting_M74226

@[expose] public section

noncomputable section

namespace Ari_102.PrimeLocalAnalysis.PrimeMeasureBounds_6

variable {p : ℕ} [Fact p.Prime] {L : Type} {ι ι' : ℕ ↪ ℕ}

theorem exists_reduction_factorization {V : Type} [AddCommGroup V] [Module (ZMod p) V] {f g : finite_coordinate_space p →ₗ[ZMod p] V}
    (h : ∀ n, f (e p n) = g (e p n)) : f = g :=
  Finsupp.lhom_ext' fun n => LinearMap.ext_ring (h n)

private theorem chart_reindex_eq_zero (φ : CommonFormallyEtaleHypersurfaceChart p) {x : finite_coordinate_space p} (hx : ∀ m, x (ι m) = 0) : chart_condition_reindex ι φ x = 0 :=
  (congrArg φ
    (Finsupp.ext hx : Finsupp.lcomapDomain (R := ZMod p) (M := ZMod p) ι ι.injective x = 0)).trans
    (map_zero φ)

theorem reindexed_chart_zero_off_range (φ : CommonFormallyEtaleHypersurfaceChart p) {n : ℕ} (h : n ∉ Set.range ι) : chart_condition_reindex ι φ (e p n) = 0 :=
  chart_reindex_eq_zero φ fun m => by simp [e, show n ≠ ι m from fun k => h ⟨m, k.symm⟩]

theorem chart_reindex_disjoint_eq_zero (h : Disjoint (Set.range ι) (Set.range ι')) (φ : CommonFormallyEtaleHypersurfaceChart p) (v : finite_coordinate_space p) :
    chart_condition_reindex ι φ (rescale_invariant_form ι' v) = 0 :=
  chart_reindex_eq_zero φ fun m => Finsupp.mapDomain_of_notMem_range _ _ (Set.disjoint_left.1 h ⟨m, rfl⟩)

theorem rescale_invariant_form_ne_zero {v : finite_coordinate_space p} (h : v ≠ 0) : rescale_invariant_form ι v ≠ 0 := fun h0 =>
  h (Finsupp.mapDomain_injective ι.injective (h0.trans Finsupp.mapDomain_zero.symm))

theorem action_fixes_extended_vector {g : residue_linear_subgroup p} (h : ∀ n, g.1 (e p (ι n)) = e p (ι n))
    (v : finite_coordinate_space p) : g.1 (rescale_invariant_form ι v) = rescale_invariant_form ι v :=
  LinearMap.congr_fun (exists_reduction_factorization (f := g.1.toLinearMap ∘ₗ rescale_invariant_form ι) (g := rescale_invariant_form ι) fun n => by
    simp [reindex_basis, h]) v

def residue_action_compatible (t : L → ℕ ↪ ℕ) (s : Finset L) (δ : residue_linear_subgroup p →* residue_linear_subgroup p) : Prop := ∀ g,
  (∀ l ∈ s, ∀ v, (δ g).1 (rescale_invariant_form (t l) v) = rescale_invariant_form (t l) (g.1 v)) ∧
    ∀ n, (∀ l ∈ s, n ∉ Set.range (t l)) → (δ g).1 (e p n) = e p n

abbrev quadruple_pair_condition (t : L → ℕ ↪ ℕ) : Prop :=
  Pairwise fun a b => Disjoint (Set.range (t a)) (Set.range (t b))

theorem exists_weighted_local_family {t : L → ℕ ↪ ℕ} (ht : quadruple_pair_condition t) (s : Finset L) :
    ∃ δ : residue_linear_subgroup p →* residue_linear_subgroup p, residue_action_compatible t s δ := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨1, fun g => ⟨by simp, fun n _ => rfl⟩⟩
  | insert a s is_unit_of_invertible_change ih =>
    obtain ⟨δ, hδ⟩ := ih
    obtain ⟨ρ, hρ⟩ := exists_action_fixing_complement (p := p) (t a)
    have h_ne_zero_1125 : ∀ g v, (δ g).1 (rescale_invariant_form (t a) v) = rescale_invariant_form (t a) v := fun g =>
      action_fixes_extended_vector fun k => (hδ g).2 _ fun l hl =>
        Set.disjoint_right.1 (ht (ne_of_mem_of_not_mem hl is_unit_of_invertible_change)) ⟨k, rfl⟩
    have h_le_5360 : ∀ g, ∀ l ∈ s, ∀ v, (ρ g).1 (rescale_invariant_form (t l) v) = rescale_invariant_form (t l) v := fun g l hl =>
      action_fixes_extended_vector fun k => (hρ g).2 _ (Set.disjoint_left.1 (ht (ne_of_mem_of_not_mem hl is_unit_of_invertible_change)) ⟨k, rfl⟩)
    have hcomm : ∀ g h, ρ h * δ g = δ g * ρ h := by
      intro g h
      refine Subtype.ext (LinearEquiv.toLinearMap_injective (exists_reduction_factorization fun n => ?_))
      change (ρ h).1 ((δ g).1 _) = (δ g).1 ((ρ h).1 _)
      by_cases hna : n ∈ Set.range (t a)
      · obtain ⟨m, rfl⟩ := hna
        rw [← reindex_basis, h_ne_zero_1125, (hρ h).1, h_ne_zero_1125]
      · by_cases hns : ∃ l ∈ s, n ∈ Set.range (t l)
        · obtain ⟨l, hl, m, rfl⟩ := hns
          rw [(hρ h).2 _ hna, ← reindex_basis, (hδ g).1 l hl, h_le_5360 h l hl]
        · push Not at hns
          rw [(hδ g).2 _ hns, (hρ h).2 _ hna, (hδ g).2 _ hns]
    refine ⟨{ toFun := fun g => ρ g * δ g, map_one' := by simp, map_mul' := fun g h => ?_ },
      fun g => ⟨fun l hl v => ?_, fun n hn => ?_⟩⟩
    · simp only [map_mul, mul_assoc, ← mul_assoc (ρ h), hcomm g h]
    · change (ρ g).1 ((δ g).1 _) = _
      rcases Finset.mem_insert.1 hl with rfl | hl
      · rw [h_ne_zero_1125, (hρ g).1]
      · rw [(hδ g).1 l hl, h_le_5360 g l hl]
    · change (ρ g).1 ((δ g).1 _) = _
      rw [(hδ g).2 n fun l hl => hn l (Finset.mem_insert_of_mem hl),
        (hρ g).2 n (hn a (Finset.mem_insert_self a s))]

theorem residue_action_compatible.chart_action_reindex [Fintype L] {t : L → ℕ ↪ ℕ} (ht : quadruple_pair_condition t) {δ : residue_linear_subgroup p →* residue_linear_subgroup p}
    (h : residue_action_compatible t Finset.univ δ)
    (g : residue_linear_subgroup p) (l : L) (φ : CommonFormallyEtaleHypersurfaceChart p) : chart_action_reindex (δ g) (chart_condition_reindex (t l) φ) = chart_condition_reindex (t l) (chart_action_reindex g φ) := by
  refine exists_reduction_factorization fun n => ?_
  show chart_condition_reindex (t l) φ ((δ g)⁻¹.1 (e p n)) = chart_condition_reindex (t l) (Ari_102.PrimeLocalAnalysis.chart_action_reindex g φ) (e p n)
  rw [← map_inv]
  by_cases hb : ∃ l', n ∈ Set.range (t l')
  · obtain ⟨l', m, rfl⟩ := hb
    rw [← reindex_basis, (h g⁻¹).1 l' (Finset.mem_univ l')]
    by_cases hl : l = l'
    · subst hl; rw [reindex_chart_apply, reindex_chart_apply]; rfl
    · rw [chart_reindex_disjoint_eq_zero (ht hl), chart_reindex_disjoint_eq_zero (ht hl)]
  · push Not at hb
    rw [(h g⁻¹).2 n fun l' _ => hb l']; simp [reindexed_chart_zero_off_range _ (hb l)]

end Ari_102.PrimeLocalAnalysis.PrimeMeasureBounds_6
