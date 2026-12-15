module

public import P.PrimePowerLiftConditionReindex_M74183

import P.UniformCriterionIffCongruent_M12953
import P.EntropyLeOfObservable_M67268

@[expose] public section

open MeasureTheory

open scoped BigOperators

noncomputable section

namespace Ari_102.PrimeLocalAnalysis

variable {Γ Δ Θ : Type}

theorem conj {Z Z' : characteristic_locus → Γ} {I : Finset prime_measure_index} (h : DependsOn Z (I : Set prime_measure_index))
    (h' : DependsOn Z' (I : Set prime_measure_index))
    (hl : residue_families_compatible Z Z') : ∃ g : residue_coordinate_space, Renaming g.1 I ∧ prime_power_lift_condition_reindex g Z = Z' := by
  classical
  obtain ⟨g, hg, h_lt_599⟩ :=
    exists_disjoint_reindexing I Z Z' (depends_on_iff_kernel_condition.1 h) (depends_on_iff_kernel_condition.1 h') fun c => by
    have h := (FiniteMeasureModels.compatible_extension_property h (· = c)).symm.trans
      ((hl c).trans (FiniteMeasureModels.compatible_extension_property h' (· = c)))
    rw [complex_function_condition_2.thi_100, complex_function_condition_2.thi_100, div_left_inj' (Nat.cast_ne_zero.2 Fintype.card_ne_zero),
      Nat.cast_inj] at h
    exact h
  exact ⟨⟨g, I, hg⟩, hg, funext fun ω => (h_lt_599 _).symm.trans (congrArg Z' (g.apply_symm_apply ω))⟩

theorem conj' {Z Z' : characteristic_locus → Γ} (h : Loc Z) (h' : Loc Z') (hl : residue_families_compatible Z Z') :
    ∃ g : residue_coordinate_space, prime_power_lift_condition_reindex g Z = Z' :=
  (FiniteMeasureModels.exists_common_finite_support_1 h h').elim fun _ ⟨hI, hI'⟩ =>
    (conj hI hI' hl).imp fun _ => And.right

namespace FiniteMeasureModels

theorem weight_three_modular_form_comparison {Z Y : characteristic_locus → Γ} {Z' Y' : characteristic_locus → Δ} (h : Loc (exi_114 Z Z')) (h' : Loc (exi_114 Y Y'))
    (hl : residue_families_compatible (exi_114 Z Z') (exi_114 Y Y')) : ∃ g : residue_coordinate_space, prime_power_lift_condition_reindex g Z = Y ∧ prime_power_lift_condition_reindex g Z' = Y' :=
  (conj' h h' hl).imp fun _ hg => ⟨funext fun ω => congrArg Prod.fst (congrFun hg ω),
    funext fun ω => congrArg Prod.snd (congrFun hg ω)⟩

open Classical in
theorem mismatch_set_equiv {X : Type} [Fintype X] (f f' : X → Γ) : ∃ (e : Equiv.Perm X) (A : Set Γ),
    complex_function_condition_2.thi_100 (fun x => f x ≠ f' (e x)) = complex_function_condition_2.thi_100 (fun x => f x ∈ A) - complex_function_condition_2.thi_100 fun x => f' x ∈ A := by
  classical
  obtain ⟨e, -, he⟩ := Finset.exists_min_image (Finset.univ : Finset (Equiv.Perm X))
    (fun e => (Finset.univ.filter fun x => f x ≠ f' (e x)).card) Finset.univ_nonempty
  have key : ∀ x y, f x ≠ f' (e x) → f y ≠ f' (e y) → f' (e x) ≠ f y := by
    intro x y hx hy hxy
    refine (he _ (Finset.mem_univ (e * Equiv.swap x y))).not_gt ((Finset.card_le_card
      (t := (Finset.univ.filter fun x => f x ≠ f' (e x)).erase y) fun z hz => ?_).trans_lt
      (Finset.card_erase_lt_of_mem (by simpa using hy)))
    simp only [Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and] at hz ⊢
    rw [Equiv.Perm.mul_apply] at hz
    rcases eq_or_ne z y with rfl | hzy
    · simp [hxy] at hz
    by_cases hzx : z = x
    · exact ⟨hzy, hzx ▸ hx⟩
    · exact ⟨hzy, by rwa [Equiv.swap_apply_of_ne_of_ne hzx hzy] at hz⟩
  refine ⟨e, f '' {x | f x ≠ f' (e x)}, ?_⟩
  rw [← measure_comp_equiv e (fun x => f' x ∈ f '' _)]
  simp only [complex_function_condition_2.thi_100, ← sub_div, Finset.card_filter, Nat.cast_sum, ← Finset.sum_sub_distrib]
  refine congrArg (· / _) (Finset.sum_congr rfl fun x _ => ?_)
  by_cases hx : f x = f' (e x)
  · simp [hx]
  · have hA : f' (e x) ∉ f '' {x | f x ≠ f' (e x)} := fun ⟨y, hy, hyx⟩ => key x y hx hy hyx.symm
    simp [hx, hA]
    exact ⟨x, hx, rfl⟩

end FiniteMeasureModels

theorem exists_residue_coupling_1 {Z Z' : characteristic_locus → Γ} {I : Finset prime_measure_index} (h : DependsOn Z (I : Set prime_measure_index))
    (h' : DependsOn Z' (I : Set prime_measure_index)) {ε : ℝ}
    (hl : ∀ A : Set Γ, thi_100 (fun ω => Z ω ∈ A) - thi_100 (fun ω => Z' ω ∈ A) ≤ ε) :
    ∃ g : residue_coordinate_space, Renaming g.1 I ∧ thi_100 (fun ω => prime_power_lift_condition_reindex g Z ω ≠ Z' ω) ≤ ε := by
  obtain ⟨e, A, he⟩ := FiniteMeasureModels.mismatch_set_equiv
    (fun b : FiniteMeasureModels.finite_configuration_1 I => Z (exists_countable_compatible_extension I b)) (fun b => Z' (exists_countable_compatible_extension I b))
  obtain ⟨g, hg, has_independent_restrictions⟩ := exists_admissible_permutation I e
  refine ⟨⟨g, I, hg⟩, hg, ?_⟩
  have h_loc_20356 : ∀ ω, fin_110 I (g.symm ω) = e.symm (fin_110 I ω) := fun ω => e.eq_symm_apply.2 <|
    funext fun n => (has_independent_restrictions _ n).symm.trans (congrFun (g.apply_symm_apply ω) ↑n)
  have hpr : (thi_100 fun ω => prime_power_lift_condition_reindex ⟨g, I, hg⟩ Z ω ≠ Z' ω) =
      thi_100 fun ω => Z (exists_countable_compatible_extension I (e.symm (fin_110 I ω))) ≠ Z' (exists_countable_compatible_extension I (fin_110 I ω)) :=
    FiniteMeasureModels.frame_matrix_congr fun ω => by
      rw [← h_loc_20356, FiniteMeasureModels.apply_extension_projection h, FiniteMeasureModels.apply_extension_projection h']
      exact Iff.rfl
  have hA := hl A
  rw [FiniteMeasureModels.compatible_extension_property h (· ∈ A), FiniteMeasureModels.compatible_extension_property h' (· ∈ A), ← he,
    ← FiniteMeasureModels.measure_comp_equiv e.symm] at hA
  simp only [Equiv.apply_symm_apply] at hA
  rwa [hpr, FiniteMeasureModels.uniform_event_pullback_eq (finite_projection_uniformization I)
    (fun b => Z (exists_countable_compatible_extension I (e.symm b)) ≠ Z' (exists_countable_compatible_extension I b))]

theorem exists_reindex_of_indep [Fintype Γ] {E : characteristic_locus → Γ} {Z : characteristic_locus → Δ} (hE : siegel_uniformization_1 E) (h : Indep E Z)
    (e : Δ → Γ ≃ Γ) : ∃ g : residue_coordinate_space, prime_power_lift_condition_reindex g E = (fun ω => e (Z ω) (E ω)) ∧ prime_power_lift_condition_reindex g Z = Z :=
  let ⟨hle_121, h_arg_11545⟩ := Indep.finite_polynomial_system_estimate hE h e
  FiniteMeasureModels.weight_three_modular_form_comparison (Loc.exi_114 h.1 h.2.1) (Loc.exi_114 h_arg_11545.1 h_arg_11545.2.1)
    (FiniteMeasureModels.joint_law_eq_of_uniform_indep h h_arg_11545 (FiniteMeasureModels.uniformizations_equivalent hE hle_121) fun _ => rfl)

theorem Renaming.reindex_eq_self_of_depends_on {g : residue_coordinate_space} {I J : Finset prime_measure_index} (h : Renaming g.1 I) (hd : Disjoint I J)
    {Z : characteristic_locus → Γ} (int_109 : DependsOn Z (J : Set prime_measure_index)) : prime_power_lift_condition_reindex g Z = Z :=
  funext fun ω => int_109 fun n hn =>
    congrFun (show _ = _ from h.exi_104.1 ω) ⟨n, Finset.disjoint_right.1 hd hn⟩

namespace FiniteMeasureModels

theorem coordinate_perm_symm_apply (τ : ℕ → Equiv.Perm ℕ) (ω : characteristic_locus) (n : prime_measure_index) :
    (coordinatewise_perm τ).symm ω n = ω (permute_prime_index τ n) := rfl

theorem coordinate_perm_symm {τ : ℕ → Equiv.Perm ℕ} (inv : ∀ n, permute_prime_index τ (permute_prime_index τ n) = n) :
    (coordinatewise_perm τ).symm = coordinatewise_perm τ := by
  refine Equiv.ext fun ω => funext fun n => ?_
  rw [coordinate_perm_symm_apply]
  exact congrArg (fun m : ℕ => (show Fin (n.1 + 2) from ω (n.1, m)))
    ((Equiv.symm_apply_eq _).2 (congrArg Prod.snd (inv ((n.1, n.2) : prime_measure_index))).symm).symm

theorem renaming_of_fixed_complement {τ : ℕ → Equiv.Perm ℕ} (inv : ∀ n, permute_prime_index τ (permute_prime_index τ n) = n)
    {S : Finset prime_measure_index} (fix : ∀ n ∉ S, permute_prime_index τ n = n) : Renaming (coordinatewise_perm τ) S := by
  rw [← coordinate_perm_symm inv]
  refine ⟨fun ω => ?_, fun ω ω' h => ?_⟩
  · unfold Ari_102.exists_common_exceptional_integer
    rw [Setoid.ker_def]
    funext n
    rw [coordinate_perm_symm_apply]
    exact eq_of_heq (congr_arg_heq ω (fix n n.2))
  · unfold Ari_102.exists_integral_tuple_of_valuation_bound at h ⊢
    rw [Setoid.ker_def] at h ⊢
    funext n
    have hmem : permute_prime_index τ n ∈ S := by_contra fun hm => hm ((inv n).symm.trans (fix _ hm) ▸ n.2)
    rw [coordinate_perm_symm_apply, coordinate_perm_symm_apply]
    exact congrFun h ⟨_, hmem⟩

end FiniteMeasureModels

private theorem exists_lipschitz_remainder (I : Finset prime_measure_index) : ∃ N, 0 < N ∧ ∀ n ∈ I, n.2 < N :=
  ⟨I.sup (fun n : prime_measure_index => n.2) + 1, Nat.succ_pos _,
    fun _ hn => Nat.lt_succ_of_le (Finset.le_sup (f := fun n : prime_measure_index => n.2) hn)⟩

private noncomputable def prime_index_complexity (I : Finset prime_measure_index) (d k m : ℕ) : ℕ :=
  open Classical in if (k, m) ∈ I then m + d else if d ≤ m ∧ (k, m - d) ∈ I then m - d else m

private theorem exists_compatible_residue_shift (I : Finset prime_measure_index) {d : ℕ} (hI : ∀ n ∈ I, n.2 < d) :
    ∃ g : residue_coordinate_space, residue_index_sets_compatible g I (I.image (fun n : prime_measure_index => (n.1, n.2 + d))) := by
  have inv : ∀ k, Function.Involutive (prime_index_complexity I d k) := fun k m => by
    by_cases h1 : (k, m) ∈ I
    · have h2 : (k, m + d) ∉ I := fun h => absurd (hI _ h) (Nat.not_lt.2 (Nat.le_add_left d m))
      simp [prime_index_complexity, h1, h2]
    · by_cases h2 : d ≤ m ∧ (k, m - d) ∈ I <;> simp [prime_index_complexity, h1, h2]
  let τ : ℕ → Equiv.Perm ℕ := fun k => (inv k).toPerm _
  have hτ : ∀ n : prime_measure_index, permute_prime_index τ (permute_prime_index τ n) = n := fun n => Prod.ext rfl (inv n.1 n.2)
  have hoff : ∀ n, n ∉ I → n ∉ I.image (fun n : prime_measure_index => (n.1, n.2 + d)) → permute_prime_index τ n = n :=
    fun n h1 h2 => Prod.ext rfl <| show prime_index_complexity I d n.1 n.2 = n.2 by
    have h3 : ¬ (d ≤ n.2 ∧ (n.1, n.2 - d) ∈ I) := fun ⟨hle, hmem⟩ =>
      h2 (Finset.mem_image.2 ⟨_, hmem, Prod.ext rfl (Nat.sub_add_cancel hle)⟩)
    simp only [prime_index_complexity, show ((n.1, n.2) : prime_measure_index) ∉ I from h1, h3, ite_false]
  refine ⟨⟨coordinatewise_perm τ, ⟨_, FiniteMeasureModels.renaming_of_fixed_complement hτ fun n hn =>
    (Finset.notMem_union.1 hn).elim (hoff n)⟩⟩, τ, rfl, hτ,
    Finset.image_congr fun n hn => Prod.ext rfl ?_, hoff⟩
  show prime_index_complexity I d n.1 n.2 = n.2 + d
  simp only [prime_index_complexity, show ((n.1, n.2) : prime_measure_index) ∈ I from hn, ite_true]

theorem residue_index_sets_compatible.renaming {g : residue_coordinate_space} {I I' : Finset prime_measure_index} (h : residue_index_sets_compatible g I I') :
    Renaming g.1 (I ∪ I') ∧ g * g = 1 := by
  obtain ⟨τ, hg, hτ, -, hoff⟩ := h
  refine ⟨hg ▸ FiniteMeasureModels.renaming_of_fixed_complement hτ fun n hn =>
    (Finset.notMem_union.1 hn).elim (hoff n), Subtype.ext ?_⟩
  rw [Subgroup.coe_mul, hg, OneMemClass.coe_one, mul_eq_one_iff_eq_inv, Equiv.Perm.inv_def,
    FiniteMeasureModels.coordinate_perm_symm hτ]

theorem exists_disjoint_translate (I J : Finset prime_measure_index) :
    ∃ (g : residue_coordinate_space) (I' : Finset prime_measure_index), Disjoint I' (I ∪ J) ∧ residue_index_sets_compatible g I I' := by
  obtain ⟨N, -, hlt⟩ := exists_lipschitz_remainder (I ∪ J)
  obtain ⟨g, hg⟩ := exists_compatible_residue_shift I (d := N) fun n hn => hlt n (Finset.mem_union_left _ hn)
  refine ⟨g, _, Finset.disjoint_left.2 fun n hn hn' => ?_, hg⟩
  obtain ⟨m, -, rfl⟩ := Finset.mem_image.1 hn
  exact Nat.not_lt.2 (Nat.le_add_left N m.2) (hlt _ hn')

theorem residue_index_sets_compatible.depends_on_residue_reindex {g : residue_coordinate_space} {I I' J : Finset prime_measure_index} (h : residue_index_sets_compatible g I I') (blo_104 : Disjoint J (I ∪ I'))
    {Z : characteristic_locus → Γ} (int_109 : DependsOn Z ((J ∪ I : Finset prime_measure_index) : Set prime_measure_index)) :
    DependsOn (prime_power_lift_condition_reindex g Z) ((J ∪ I' : Finset prime_measure_index) : Set prime_measure_index) := by
  obtain ⟨τ, hg, -, h_loc_2541, hoff⟩ := h
  intro ω ω' hω
  show Z (g.1.symm ω) = Z (g.1.symm ω')
  rw [hg]
  refine int_109 fun n hn => ?_
  rw [FiniteMeasureModels.coordinate_perm_symm_apply, FiniteMeasureModels.coordinate_perm_symm_apply]
  refine hω _ ?_
  rcases Finset.mem_union.1 hn with hn | hn
  · rw [(Finset.notMem_union.1 (Finset.disjoint_left.1 blo_104 hn)).elim (hoff n)]
    exact Finset.mem_union_left _ hn
  · exact Finset.mem_union_right _ (h_loc_2541 ▸ Finset.mem_image_of_mem _ hn)

private theorem depends_on_residue_reindex_1 {g : residue_coordinate_space} {I I' : Finset prime_measure_index} (h : residue_index_sets_compatible g I I')
    {Z : characteristic_locus → Γ} (int_109 : DependsOn Z ↑I) : DependsOn (prime_power_lift_condition_reindex g Z) ↑I' := by
  simpa using residue_index_sets_compatible.depends_on_residue_reindex h (J := ∅) (by simp) (by simpa using int_109)

theorem FiniteMeasureModels.exists_disjoint_dependency_set {Z : characteristic_locus → Γ} (h : Loc Z) (J : Finset prime_measure_index) :
    ∃ (g : residue_coordinate_space) (I' : Finset prime_measure_index), Disjoint J I' ∧ DependsOn (prime_power_lift_condition_reindex g Z) (I' : Set prime_measure_index) := by
  obtain ⟨I, hI⟩ := h
  obtain ⟨g, I', hd, hg⟩ := exists_disjoint_translate I J
  exact ⟨g, I', (Disjoint.mono_right Finset.subset_union_right hd).symm,
    depends_on_residue_reindex_1 hg hI⟩

theorem joint_observable_condition.exists_reindex_disjoint_dependencies {σ : Type} [Fintype σ] {Γ : σ → Type} {Z : ∀ α, characteristic_locus → Γ α}
    (h : joint_observable_condition Z) : ∃ (g : residue_coordinate_space) (I : σ → Finset prime_measure_index), Pairwise (fun α β => Disjoint (I α) (I β)) ∧
      ∀ α, DependsOn (prime_power_lift_condition_reindex g (Z α)) (I α : Set prime_measure_index) := by
  classical
  choose K hK using h.1
  obtain ⟨N, hN, hlt⟩ := exists_lipschitz_remainder (Finset.univ.biUnion K)
  let idx := Fintype.equivFin σ
  let I : σ → Finset prime_measure_index := fun α =>
    (Finset.univ.biUnion K).image fun n : prime_measure_index => (n.1, n.2 + ((idx α : ℕ) + 1) * N)
  choose g' hg' using fun α => exists_compatible_residue_shift (Finset.univ.biUnion K)
    (d := ((idx α : ℕ) + 1) * N) fun n hn =>
      (hlt n hn).trans_le (Nat.le_mul_of_pos_left N (by omega))
  have h_linIndep_45 : ∀ α, DependsOn (prime_power_lift_condition_reindex (g' α) (Z α)) ↑(I α) := fun α => depends_on_residue_reindex_1 (hg' α)
    ((hK α).mono (Finset.coe_subset.2 (Finset.subset_biUnion_of_mem K (Finset.mem_univ α))))
  have hdisj : Pairwise fun α β => Disjoint (I α) (I β) := fun α β eva_108 =>
    Finset.disjoint_left.2 fun x hα hβ => eva_108 (idx.injective (Fin.ext (by
      obtain ⟨n, hn, rfl⟩ := Finset.mem_image.1 hα
      obtain ⟨m, hm, he⟩ := Finset.mem_image.1 hβ
      have h2 := congrArg (· / N) (congrArg Prod.snd he)
      simp only [Nat.add_mul_div_right _ _ hN, Nat.div_eq_of_lt (hlt n hn),
        Nat.div_eq_of_lt (hlt m hm)] at h2
      omega)))
  have hindep := FiniteMeasureModels.independent_of_disjoint_dependencies h_linIndep_45 hdisj
  have h_loc_19963 : residue_families_compatible (fun ω α => Z α ω) (fun ω α => prime_power_lift_condition_reindex (g' α) (Z α) ω) := fun c => by
    simp only [funext_iff, h.2 c, hindep.2 c,
      fun α => FiniteMeasureModels.residue_compatible_of_local (h.1 α) (g' α) (c α)]
  obtain ⟨g, hg⟩ := conj' (Loc.wei_100 h.1) (Loc.wei_100 hindep.1) h_loc_19963
  exact ⟨g, I, hdisj, fun α =>
    (funext fun ω => congrFun (congrFun hg ω) α : prime_power_lift_condition_reindex g (Z α) = prime_power_lift_condition_reindex (g' α) (Z α)) ▸ h_linIndep_45 α⟩

end Ari_102.PrimeLocalAnalysis
