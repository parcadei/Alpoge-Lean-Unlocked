module

public import P.Core_M98568

@[expose] public section

noncomputable section
namespace Ari_102.PrimeLocalAnalysis.FiniteSetMeasure

variable {Γ Δ : Type}

theorem invariant_pair_approximation_iff {I : Finset prime_measure_index} {ω ω' : characteristic_locus} : exists_integral_tuple_of_valuation_bound I ω ω' ↔ ∀ n ∈ I, ω n = ω' n :=
  ⟨fun h n hn => congrFun h ⟨n, hn⟩, fun h => funext fun n => h n.1 n.2⟩

theorem uniform_criterion_iff_congruent {I : Finset prime_measure_index} {ω ω' : characteristic_locus} : exists_common_exceptional_integer I ω ω' ↔ ∀ n ∉ I, ω n = ω' n :=
  ⟨fun h n hn => congrFun h ⟨n, hn⟩, fun h => funext fun n => h n.1 n.2⟩

theorem supported_action_iff {g : Equiv.Perm characteristic_locus} {I : Finset prime_measure_index} : Renaming g I ↔
    (∀ ω, ∀ n ∉ I, g ω n = ω n) ∧ ∀ ω ω', (∀ n ∈ I, ω n = ω' n) → ∀ n ∈ I, g ω n = g ω' n := by
  simp only [Renaming, invariant_pair_approximation_iff, uniform_criterion_iff_congruent]

theorem reindex_mul (g h : residue_coordinate_space) (Z : characteristic_locus → Γ) : prime_power_lift_condition_reindex (g * h) Z = prime_power_lift_condition_reindex g (prime_power_lift_condition_reindex h Z) := rfl

theorem residue_reindex_one (Z : characteristic_locus → Γ) : prime_power_lift_condition_reindex 1 Z = Z := rfl

theorem reindex_inv_reindex_1 (g : residue_coordinate_space) (Z : characteristic_locus → Γ) : prime_power_lift_condition_reindex g⁻¹ (prime_power_lift_condition_reindex g Z) = Z := by
  rw [← reindex_mul, inv_mul_cancel, residue_reindex_one]

theorem even_coordinate_pair_identity (g : residue_coordinate_space) (Z : characteristic_locus → Γ) (Z' : characteristic_locus → Δ) : prime_power_lift_condition_reindex g (exi_114 Z Z') = exi_114 (prime_power_lift_condition_reindex g Z) (prime_power_lift_condition_reindex g Z') := rfl

theorem reindex_fixed_of_fixed {Z : characteristic_locus → Γ} {Z' : characteristic_locus → Δ} (int_109 : observable_relation Z Z') {g : residue_coordinate_space} (hg : prime_power_lift_condition_reindex g Z' = Z') :
    prime_power_lift_condition_reindex g Z = Z := funext fun ω => int_109 _ _ (congrFun hg ω)

theorem trace_bound_observable_of_projection {Z : characteristic_locus → Γ} {I : Finset prime_measure_index} (int_109 : DependsOn Z (I : Set prime_measure_index)) : observable_relation Z (fin_110 I) :=
  fun _ _ h => int_109 fun n hn => congrFun h ⟨n, hn⟩

theorem finite_coordinate_projection_depends_on (I : Finset prime_measure_index) : DependsOn (fin_110 I) (I : Set prime_measure_index) :=
  fun _ _ h => funext fun n => h n.1 n.2

theorem depends_on_of_relation {Z : characteristic_locus → Γ} {Z' : characteristic_locus → Δ} (int_109 : observable_relation Z Z') {I : Set prime_measure_index} (h : DependsOn Z' I) :
    DependsOn Z I := fun _ _ e => int_109 _ _ (h e)

theorem depends_on_pair_union {Z : characteristic_locus → Γ} {Z' : characteristic_locus → Δ} {I I' : Finset prime_measure_index} (h : DependsOn Z (I : Set prime_measure_index))
    (h' : DependsOn Z' (I' : Set prime_measure_index)) : DependsOn (exi_114 Z Z') ((I ∪ I' : Finset prime_measure_index) : Set prime_measure_index) :=
  fun _ _ e => Prod.ext (h fun n hn => e n (by simp [Finset.mem_coe.1 hn]))
    (h' fun n hn => e n (by simp [Finset.mem_coe.1 hn]))

theorem disjoint_renamings_commute {g h : residue_coordinate_space} {I I' : Finset prime_measure_index} (hg : Renaming g.1 I) (hh : Renaming h.1 I')
    (hd : Disjoint I I') : g * h = h * g := by
  obtain ⟨g₁, g₂⟩ := supported_action_iff.1 hg
  obtain ⟨h₁, h₂⟩ := supported_action_iff.1 hh
  refine Subtype.ext (Equiv.ext fun ω => funext fun n => ?_)
  change g.1 (h.1 ω) n = h.1 (g.1 ω) n
  by_cases hn : n ∈ I
  · rw [h₁ _ n (Finset.disjoint_left.1 hd hn)]
    exact g₂ _ _ (fun m hm => h₁ _ m (Finset.disjoint_left.1 hd hm)) n hn
  · rw [g₁ _ n hn]
    by_cases hn' : n ∈ I'
    · exact (h₂ _ _ (fun m hm => g₁ _ m (Finset.disjoint_right.1 hd hm)) n hn').symm
    · rw [h₁ _ n hn', h₁ _ n hn', g₁ _ n hn]

def relation_at_residue (Y Y' : RelationTerm prime_measure_index) (g : residue_coordinate_space) : Prop :=
  (∀ ω, Y (g.1 ω) ω) ∧ ∀ ω ω', Y' ω ω' → Y' (g.1 ω) (g.1 ω')

theorem disjoint_renaming_iff {I : Finset prime_measure_index} {g : residue_coordinate_space} :
    relation_at_residue (exists_integral_tuple_of_valuation_bound I) (exists_common_exceptional_integer I) g ↔ ∃ I', Renaming g.1 I' ∧ Disjoint I I' := by
  simp only [relation_at_residue, invariant_pair_approximation_iff, uniform_criterion_iff_congruent]
  constructor
  · rintro ⟨k₁, k₂⟩
    obtain ⟨J, blo_104⟩ := g.2
    obtain ⟨g₁, g₂⟩ := supported_action_iff.1 blo_104
    refine ⟨J \ I, supported_action_iff.2 ⟨fun ω n hn => ?_, fun ω ω' e n hn => ?_⟩, Finset.disjoint_sdiff⟩
    · by_cases hI : n ∈ I
      · exact k₁ ω n hI
      · exact g₁ ω n fun hJ' => hn (Finset.mem_sdiff.2 ⟨hJ', hI⟩)
    · obtain ⟨h_mem_733, hnI⟩ := Finset.mem_sdiff.1 hn
      let ω₁ : characteristic_locus := fun m => if m ∈ I then ω' m else ω m
      have e₁ : g.1 ω n = g.1 ω₁ n := k₂ ω ω₁ (fun m hm => by simp [ω₁, hm]) n hnI
      have e₂ : g.1 ω₁ n = g.1 ω' n := g₂ ω₁ ω' (fun m hm => by
        by_cases hI : m ∈ I
        · simp [ω₁, hI]
        · simpa [ω₁, hI] using e m (Finset.mem_sdiff.2 ⟨hm, hI⟩)) n h_mem_733
      exact e₁.trans e₂
  · rintro ⟨I', hI', hd⟩
    obtain ⟨g₁, g₂⟩ := supported_action_iff.1 hI'
    refine ⟨fun ω n hn => g₁ ω n (Finset.disjoint_left.1 hd hn), fun ω ω' e n hn => ?_⟩
    by_cases hn' : n ∈ I'
    · exact g₂ ω ω' (fun m hm => e m (Finset.disjoint_right.1 hd hm)) n hn'
    · rw [g₁ ω n hn', g₁ ω' n hn', e n hn]

theorem move_iff_conjugate {Y Y' : RelationTerm prime_measure_index} (k g : residue_coordinate_space) :
    relation_at_residue (Y.move k.1) (Y'.move k.1) g ↔ relation_at_residue Y Y' (k⁻¹ * g * k) := by
  constructor
  · rintro ⟨k₁, k₂⟩
    refine ⟨fun ω => ?_, fun ω ω' e => k₂ (k.1 ω) (k.1 ω') ?_⟩
    · have : Y (k.1.symm (g.1 (k.1 ω))) (k.1.symm (k.1 ω)) := k₁ (k.1 ω)
      rwa [Equiv.symm_apply_apply] at this
    · change Y' (k.1.symm (k.1 ω)) (k.1.symm (k.1 ω'))
      rwa [Equiv.symm_apply_apply, Equiv.symm_apply_apply]
  · rintro ⟨k₁, k₂⟩
    refine ⟨fun ω => ?_, fun ω ω' e => ?_⟩
    · have : Y (k.1.symm (g.1 (k.1 (k.1.symm ω)))) (k.1.symm ω) := k₁ (k.1.symm ω)
      rwa [Equiv.apply_symm_apply] at this
    · have : Y' (k.1.symm (g.1 (k.1 (k.1.symm ω)))) (k.1.symm (g.1 (k.1 (k.1.symm ω')))) := k₂ _ _ e
      rwa [Equiv.apply_symm_apply, Equiv.apply_symm_apply] at this

theorem renaming_conj {σ g : residue_coordinate_space} {τ : ℕ → Equiv.Perm ℕ} (hσ : σ.1 = coordinatewise_perm τ) {I' I'' : Finset prime_measure_index}
    (hI : ∀ n, n ∈ I'' ↔ permute_prime_index τ n ∈ I') (hg : Renaming g.1 I') : Renaming (σ⁻¹ * g * σ).1 I'' := by
  obtain ⟨g₁, g₂⟩ := supported_action_iff.1 hg
  have val : ∀ ω n, (σ⁻¹ * g * σ).1 ω n = g.1 (coordinatewise_perm τ ω) (permute_prime_index τ n) := fun ω n => by
    change σ.1.symm (g.1 (σ.1 ω)) n = _
    rw [hσ]; rfl
  refine supported_action_iff.2 ⟨fun ω n hn => ?_, fun ω ω' e n hn => ?_⟩
  · rw [val, g₁ _ _ (mt (hI n).2 hn)]
    exact congrFun ((coordinatewise_perm τ).symm_apply_apply ω) n
  · rw [val, val]
    refine g₂ _ _ (fun m hm => e (m.1, (τ m.1).symm m.2) ((hI _).2 ?_)) _ ((hI n).1 hn)
    have back : permute_prime_index τ (m.1, (τ m.1).symm m.2) = m := Prod.ext rfl ((τ m.1).apply_symm_apply m.2)
    exact back.symm ▸ hm

theorem exists_conjugate_renaming {σ g : residue_coordinate_space} {J J' : Finset prime_measure_index} (hσ : residue_index_sets_compatible σ J J') {I' : Finset prime_measure_index} (hg : Renaming g.1 I') :
    ∃ I'', Renaming (σ⁻¹ * g * σ).1 I'' ∧ (Disjoint I' J' → Disjoint I'' J) ∧
      ∀ A, Disjoint A (J ∪ J') → Disjoint A I' → Disjoint A I'' := by
  obtain ⟨τ, hτ, inv, im, out⟩ := hσ
  have mem : ∀ n, n ∈ I'.image (permute_prime_index τ) ↔ permute_prime_index τ n ∈ I' := fun n => by
    rw [Finset.mem_image]
    exact ⟨fun ⟨m, hm, e⟩ => by rwa [← e, inv], fun h => ⟨_, h, inv n⟩⟩
  refine ⟨_, renaming_conj hτ mem hg, fun hd => ?_, fun A hA hd => ?_⟩
  · refine Finset.disjoint_left.2 fun n hn blo_104 => Finset.disjoint_left.1 hd ((mem n).1 hn) ?_
    exact im ▸ Finset.mem_image_of_mem _ blo_104
  · refine Finset.disjoint_left.2 fun n hn hn' => Finset.disjoint_left.1 hd hn ?_
    have blo_104 := Finset.notMem_union.1 (Finset.disjoint_left.1 hA hn)
    exact out n blo_104.1 blo_104.2 ▸ (mem n).1 hn'

end Ari_102.PrimeLocalAnalysis.FiniteSetMeasure
