module

public import P.Core_M98568
@[expose] public section
noncomputable section
namespace Ari_102.PrimeLocalAnalysis.FiniteSetMeasure
variable {Γ Δ : Type}
theorem invariant_pair_approximation_iff {I : Finset prime_measure_index} {ω ω' : characteristic_locus} : exists_integral_tuple_of_valuation_bound I ω ω' ↔ ∀ n ∈ I, ω n = ω' n := by
  rw [exists_integral_tuple_of_valuation_bound, Setoid.ker_def, funext_iff, Subtype.forall]
theorem uniform_criterion_iff_congruent {I : Finset prime_measure_index} {ω ω' : characteristic_locus} : exists_common_exceptional_integer I ω ω' ↔ ∀ n ∉ I, ω n = ω' n := by
  rw [exists_common_exceptional_integer, Setoid.ker_def, funext_iff, Subtype.forall]
theorem supported_action_iff {g : Equiv.Perm characteristic_locus} {I : Finset prime_measure_index} : Renaming g I ↔
    (∀ ω, ∀ n ∉ I, g ω n = ω n) ∧ ∀ ω ω', (∀ n ∈ I, ω n = ω' n) → ∀ n ∈ I, g ω n = g ω' n := by
  simp only [Renaming, uniform_criterion_iff_congruent, invariant_pair_approximation_iff]
theorem reindex_mul (g h : residue_coordinate_space) (Z : characteristic_locus → Γ) : prime_power_lift_condition_reindex (g * h) Z = prime_power_lift_condition_reindex g (prime_power_lift_condition_reindex h Z) := rfl
theorem residue_reindex_one (Z : characteristic_locus → Γ) : prime_power_lift_condition_reindex 1 Z = Z := rfl
theorem reindex_inv_reindex_1 (g : residue_coordinate_space) (Z : characteristic_locus → Γ) : prime_power_lift_condition_reindex g⁻¹ (prime_power_lift_condition_reindex g Z) = Z :=
  funext fun _ => by simp [prime_power_lift_condition_reindex, Equiv.Perm.inv_def]
theorem even_coordinate_pair_identity (g : residue_coordinate_space) (Z : characteristic_locus → Γ) (Z' : characteristic_locus → Δ) :
    prime_power_lift_condition_reindex g (exi_114 Z Z') = exi_114 (prime_power_lift_condition_reindex g Z) (prime_power_lift_condition_reindex g Z') := rfl
theorem reindex_fixed_of_fixed {Z : characteristic_locus → Γ} {Z' : characteristic_locus → Δ} (int_109 : observable_relation Z Z') {g : residue_coordinate_space}
    (hg : prime_power_lift_condition_reindex g Z' = Z') : prime_power_lift_condition_reindex g Z = Z := funext fun _ => int_109 _ _ (congrFun hg _)
theorem trace_bound_observable_of_projection {Z : characteristic_locus → Γ} {I : Finset prime_measure_index} (int_109 : DependsOn Z (I : Set prime_measure_index)) :
    observable_relation Z (fin_110 I) := fun _ _ hω => int_109 fun n hn => congrFun hω ⟨n, hn⟩
theorem finite_coordinate_projection_depends_on (I : Finset prime_measure_index) : DependsOn (fin_110 I) (I : Set prime_measure_index) :=
  fun _ _ h => funext fun n => h n n.2
theorem depends_on_of_relation {Z : characteristic_locus → Γ} {Z' : characteristic_locus → Δ} (int_109 : observable_relation Z Z') {I : Set prime_measure_index}
    (h : DependsOn Z' I) : DependsOn Z I := fun _ _ hω => int_109 _ _ (h hω)
theorem depends_on_pair_union {Z : characteristic_locus → Γ} {Z' : characteristic_locus → Δ} {I I' : Finset prime_measure_index}
    (h : DependsOn Z (I : Set prime_measure_index)) (h' : DependsOn Z' (I' : Set prime_measure_index)) :
    DependsOn (exi_114 Z Z') ((I ∪ I' : Finset prime_measure_index) : Set prime_measure_index) :=
  fun _ _ hω => Prod.ext (h fun n hn => hω n (by simp [hn])) (h' fun n hn => hω n (by simp [hn]))
theorem disjoint_renamings_commute {g h : residue_coordinate_space} {I I' : Finset prime_measure_index} (hg : Renaming g.1 I)
    (hh : Renaming h.1 I') (hd : Disjoint I I') : g * h = h * g := by
  rw [supported_action_iff] at hg hh
  refine Subtype.ext (Equiv.ext fun ω => funext fun n => ?_)
  simp only [Subgroup.coe_mul, Equiv.Perm.mul_apply]
  by_cases hn : n ∈ I
  · rw [hh.1 _ n (Finset.disjoint_left.1 hd hn)]
    exact hg.2 _ _ (fun m hm => hh.1 ω m (Finset.disjoint_left.1 hd hm)) n hn
  by_cases hn' : n ∈ I'
  · rw [hg.1 _ n hn]
    exact hh.2 _ _ (fun m hm => (hg.1 ω m (Finset.disjoint_right.1 hd hm)).symm) n hn'
  rw [hg.1 _ n hn, hh.1 _ n hn', hh.1 _ n hn', hg.1 _ n hn]
def relation_at_residue (Y Y' : RelationTerm prime_measure_index) (g : residue_coordinate_space) : Prop :=
  (∀ ω, Y (g.1 ω) ω) ∧ ∀ ω ω', Y' ω ω' → Y' (g.1 ω) (g.1 ω')
theorem disjoint_renaming_iff {I : Finset prime_measure_index} {g : residue_coordinate_space} :
    relation_at_residue (exists_integral_tuple_of_valuation_bound I) (exists_common_exceptional_integer I) g ↔ ∃ I', Renaming g.1 I' ∧ Disjoint I I' := by
  simp only [relation_at_residue, invariant_pair_approximation_iff, uniform_criterion_iff_congruent]
  refine ⟨fun ⟨hfix, hoff⟩ => ?_, fun ⟨I', hg, hI⟩ => ?_⟩
  · obtain ⟨J, blo_104⟩ := g.2; rw [supported_action_iff] at blo_104
    refine ⟨J \ I, supported_action_iff.2 ⟨fun ω n hn => ?_, fun ω ω' h n hn => ?_⟩, Finset.disjoint_sdiff⟩
    · by_cases hnI : n ∈ I
      exacts [hfix ω n hnI, blo_104.1 ω n fun h_mem_733 => hn (Finset.mem_sdiff.2 ⟨h_mem_733, hnI⟩)]
    obtain ⟨h_mem_733, hnI⟩ := Finset.mem_sdiff.1 hn
    let ν : characteristic_locus := fun m => if m ∈ I then ω m else ω' m
    rw [← blo_104.2 ν ω (fun m hm => ?_) n h_mem_733]
    · exact hoff ν ω' (fun m hm => by simp [ν, hm]) n hnI
    simp only [ν]; split_ifs with h_ne_zero_553
    exacts [rfl, (h m (Finset.mem_sdiff.2 ⟨hm, h_ne_zero_553⟩)).symm]
  rw [supported_action_iff] at hg
  refine ⟨fun ω n hn => hg.1 ω n (Finset.disjoint_left.1 hI hn), fun ω ω' h n hn => ?_⟩
  by_cases hn' : n ∈ I'
  · exact hg.2 ω ω' (fun m hm => h m (Finset.disjoint_right.1 hI hm)) n hn'
  simpa [hg.1 ω n hn', hg.1 ω' n hn'] using h n hn
private theorem move_iff {Y : RelationTerm prime_measure_index} {k : Equiv.Perm characteristic_locus} {a b : characteristic_locus} :
    Y.move k a b ↔ Y (k.symm a) (k.symm b) := Iff.rfl
theorem move_iff_conjugate {Y Y' : RelationTerm prime_measure_index} (k g : residue_coordinate_space) :
    relation_at_residue (Y.move k.1) (Y'.move k.1) g ↔ relation_at_residue Y Y' (k⁻¹ * g * k) := by
  simp only [relation_at_residue, move_iff, Subgroup.coe_mul, Subgroup.coe_inv, Equiv.Perm.mul_apply]
  exact ⟨fun ⟨h1, h2⟩ => ⟨fun ω => by simpa using h1 (k.1 ω), fun ω ω' h => by
      simpa using h2 (k.1 ω) (k.1 ω') (by simpa using h)⟩,
    fun ⟨h1, h2⟩ => ⟨fun ω => by simpa using h1 (k.1⁻¹ ω), fun ω ω' h => by simpa using h2 _ _ h⟩⟩
theorem renaming_conj {σ g : residue_coordinate_space} {τ : ℕ → Equiv.Perm ℕ} (hσ : σ.1 = coordinatewise_perm τ) {I' I'' : Finset prime_measure_index}
    (hI : ∀ n, n ∈ I'' ↔ permute_prime_index τ n ∈ I') (hg : Renaming g.1 I') :
    Renaming (σ⁻¹ * g * σ).1 I'' := by
  rw [supported_action_iff] at hg ⊢
  have hc : ∀ (ω : characteristic_locus) n, (σ⁻¹ * g * σ).1 ω n = g.1 (coordinatewise_perm τ ω) (permute_prime_index τ n) := fun ω n => by
    simp only [Subgroup.coe_mul, Subgroup.coe_inv, Equiv.Perm.mul_apply, hσ]; rfl
  have hb : ∀ (ω : characteristic_locus) n, coordinatewise_perm τ ω (permute_prime_index τ n) = ω n := fun ω n =>
    show ω (n.1, (τ n.1).symm (τ n.1 n.2)) = ω n by rw [Equiv.symm_apply_apply]; rfl
  refine ⟨fun ω n hn => by rw [hc, hg.1 _ _ fun h' => hn ((hI n).2 h'), hb], fun ω ω' h n hn => ?_⟩
  rw [hc, hc]; refine hg.2 _ _ (fun m hm => ?_) _ ((hI n).1 hn)
  obtain ⟨m₀, rfl⟩ : ∃ m₀, permute_prime_index τ m₀ = m :=
    ⟨(m.1, (τ m.1).symm m.2), Prod.ext rfl (Equiv.apply_symm_apply _ _)⟩
  rw [hb, hb]; exact h m₀ ((hI m₀).2 hm)
theorem exists_conjugate_renaming {σ g : residue_coordinate_space} {J J' : Finset prime_measure_index} (hσ : residue_index_sets_compatible σ J J') {I' : Finset prime_measure_index}
    (hg : Renaming g.1 I') :
    ∃ I'', Renaming (σ⁻¹ * g * σ).1 I'' ∧ (Disjoint I' J' → Disjoint I'' J) ∧
      ∀ A, Disjoint A (J ∪ J') → Disjoint A I' → Disjoint A I'' := by
  obtain ⟨τ, hστ, hinv, blo_104, hfix⟩ := hσ
  have hI : ∀ n, n ∈ I'.image (permute_prime_index τ) ↔ permute_prime_index τ n ∈ I' := fun n =>
    ⟨fun hn => by obtain ⟨m, hm, rfl⟩ := Finset.mem_image.1 hn; rwa [hinv],
      fun hn => Finset.mem_image.2 ⟨_, hn, hinv n⟩⟩
  refine ⟨_, renaming_conj hστ hI hg, fun hd => Finset.disjoint_left.2 fun n hn h_mem_733 =>
      Finset.disjoint_left.1 hd ((hI n).1 hn) (blo_104 ▸ Finset.mem_image_of_mem _ h_mem_733),
    fun A hA hAI => Finset.disjoint_left.2 fun n hnA hn => ?_⟩
  obtain ⟨h1, h2⟩ := Finset.notMem_union.1 (Finset.disjoint_left.1 hA hnA)
  exact Finset.disjoint_left.1 hAI hnA (by simpa [hfix n h1 h2] using (hI n).1 hn)
end Ari_102.PrimeLocalAnalysis.FiniteSetMeasure
