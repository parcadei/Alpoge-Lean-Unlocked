module

public import P.PrimePowerLiftConditionReindex_M74183
import P.UniformCriterionIffCongruent_M12953

@[expose] public section

open MeasureTheory
open scoped BigOperators
noncomputable section
namespace Ari_102.PrimeLocalAnalysis
variable {Γ Δ Θ : Type}

theorem conj {Z Z' : characteristic_locus → Γ} {I : Finset prime_measure_index} (h : DependsOn Z (I : Set prime_measure_index)) (h' : DependsOn Z' (I : Set prime_measure_index))
    (hl : residue_families_compatible Z Z') : ∃ g : residue_coordinate_space, Renaming g.1 I ∧ prime_power_lift_condition_reindex g Z = Z' := by
  obtain ⟨g, hg, e⟩ := exists_disjoint_reindexing I Z Z' (depends_on_iff_kernel_condition.1 h) (depends_on_iff_kernel_condition.1 h') fun a => by
    have l := hl a
    rw [event_weight_eq_finite_weight (FiniteMeasureModels.depends_on_of_observable h (FiniteMeasureModels.observable_relation_comp_1 Z (· = a))),
      event_weight_eq_finite_weight (FiniteMeasureModels.depends_on_of_observable h' (FiniteMeasureModels.observable_relation_comp_1 Z' (· = a))), finite_event_weight, finite_event_weight, complex_function_condition_2.thi_100, complex_function_condition_2.thi_100,
      div_left_inj' (Nat.cast_ne_zero.2 Fintype.card_ne_zero), Nat.cast_inj] at l
    unfold residue_fiber_card
    convert l
  exact ⟨⟨g, I, hg⟩, hg, funext fun ω => by simpa using (e (g.symm ω)).symm⟩

theorem conj' {Z Z' : characteristic_locus → Γ} (h : Loc Z) (h' : Loc Z') (hl : residue_families_compatible Z Z') : ∃ g : residue_coordinate_space, prime_power_lift_condition_reindex g Z = Z' :=
  let ⟨_, hI, hI'⟩ := FiniteMeasureModels.exists_common_finite_support_1 h h'
  (conj hI hI' hl).imp fun _ => And.right

namespace FiniteMeasureModels
theorem weight_three_modular_form_comparison {Z Y : characteristic_locus → Γ} {Z' Y' : characteristic_locus → Δ} (h : Loc (exi_114 Z Z')) (h' : Loc (exi_114 Y Y'))
    (hl : residue_families_compatible (exi_114 Z Z') (exi_114 Y Y')) : ∃ g : residue_coordinate_space, prime_power_lift_condition_reindex g Z = Y ∧ prime_power_lift_condition_reindex g Z' = Y' :=
  (conj' h h' hl).imp fun _ e =>
    ⟨funext fun ω => congrArg Prod.fst (congrFun e ω), funext fun ω => congrArg Prod.snd (congrFun e ω)⟩

open Classical in
theorem mismatch_set_equiv {X : Type} [Fintype X] (f f' : X → Γ) : ∃ (e : Equiv.Perm X) (A : Set Γ),
    complex_function_condition_2.thi_100 (fun x => f x ≠ f' (e x)) = complex_function_condition_2.thi_100 (fun x => f x ∈ A) - complex_function_condition_2.thi_100 fun x => f' x ∈ A := by
  let D : Equiv.Perm X → Finset X := fun e => Finset.univ.filter fun x => f x ≠ f' (e x)
  have mem : ∀ e x, x ∈ D e ↔ f x ≠ f' (e x) := fun e x => by simp [D]
  obtain ⟨e, he⟩ := Finite.exists_min fun e => (D e).card
  have key : ∀ x ∈ D e, ∀ y ∈ D e, f' (e x) ≠ f y := fun x hx y hy eq => by
    refine (he (e * Equiv.swap x y)).not_gt (Finset.card_lt_card ⟨fun z hz => ?_, fun sub => ?_⟩)
    · by_cases hzx : z = x
      · exact hzx ▸ hx
      by_cases hzy : z = y
      · exact hzy ▸ hy
      rwa [mem, Equiv.Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne hzx hzy, ← mem] at hz
    · have := sub hy
      rw [mem, Equiv.Perm.mul_apply, Equiv.swap_apply_right] at this
      exact this eq.symm
  refine ⟨e, f '' D e, ?_⟩
  have split : (Finset.univ.filter fun x => f x ∈ f '' D e) =
      D e ∪ Finset.univ.filter fun x => f' (e x) ∈ f '' D e := by
    ext x
    simp only [Finset.mem_union, Finset.mem_filter_univ]
    by_cases hx : x ∈ D e
    · exact iff_of_true ⟨x, hx, rfl⟩ (Or.inl hx)
    · rw [or_iff_right hx, not_not.1 ((mem e x).not.1 hx)]
  have disjoint_span_image_1 : Disjoint (D e) (Finset.univ.filter fun x => f' (e x) ∈ f '' D e) :=
    Finset.disjoint_left.2 fun x hx hx' =>
      let ⟨y, hy, eq⟩ := (Finset.mem_filter.1 hx').2
      key x hx y hy eq.symm
  rw [← measure_comp_equiv e fun x => f' x ∈ f '' D e, eq_sub_iff_add_eq]
  unfold complex_function_condition_2.thi_100
  rw [← add_div, ← Nat.cast_add]
  congr 2
  convert (Finset.card_union_of_disjoint disjoint_span_image_1).symm.trans (congrArg Finset.card split.symm)
end FiniteMeasureModels

theorem exists_residue_coupling_1 {Z Z' : characteristic_locus → Γ} {I : Finset prime_measure_index} (h : DependsOn Z (I : Set prime_measure_index))
    (h' : DependsOn Z' (I : Set prime_measure_index)) {ε : ℝ}
    (hl : ∀ A : Set Γ, thi_100 (fun ω => Z ω ∈ A) - thi_100 (fun ω => Z' ω ∈ A) ≤ ε) :
    ∃ g : residue_coordinate_space, Renaming g.1 I ∧ thi_100 (fun ω => prime_power_lift_condition_reindex g Z ω ≠ Z' ω) ≤ ε := by
  obtain ⟨e, A, he⟩ := FiniteMeasureModels.mismatch_set_equiv (fun x => Z (exists_countable_compatible_extension I x)) fun x => Z' (exists_countable_compatible_extension I x)
  obtain ⟨g, hg, act⟩ := exists_admissible_permutation I e
  let g' : residue_coordinate_space := ⟨g, I, hg⟩
  have dep : DependsOn (fun ω => Z ω ≠ Z' (g ω)) (I : Set prime_measure_index) := fun ω ω' eq =>
    congrArg₂ (· ≠ ·) (h eq) (h' (coefficient_order_condition.invariant_pair_approximation_iff.1 (hg.2 _ _ (coefficient_order_condition.invariant_pair_approximation_iff.2 eq))))
  have move : (fun ω => prime_power_lift_condition_reindex g' Z ω ≠ Z' ω) = prime_power_lift_condition_reindex g' fun ω => Z ω ≠ Z' (g ω) := funext fun ω => by simp [g']
  refine ⟨g', hg, le_trans (le_of_eq ?_) (hl A)⟩
  rw [move, frame_matrix_reindex_eq g' ⟨I, dep⟩, event_weight_eq_finite_weight dep, event_weight_eq_finite_weight (FiniteMeasureModels.depends_on_of_observable h (FiniteMeasureModels.observable_relation_comp_1 Z (· ∈ A))),
    event_weight_eq_finite_weight (FiniteMeasureModels.depends_on_of_observable h' (FiniteMeasureModels.observable_relation_comp_1 Z' (· ∈ A))), finite_event_weight, finite_event_weight, finite_event_weight, ← he]
  refine congrArg complex_function_condition_2.thi_100 (funext fun x => ?_)
  have : fin_110 I (g (exists_countable_compatible_extension I x)) = e x := (funext (act _)).trans (congrArg e (FiniteMeasureModels.projection_extension I x))
  rw [← FiniteMeasureModels.apply_extension_projection h' (g _), this]

theorem exists_reindex_of_indep [Fintype Γ] {E : characteristic_locus → Γ} {Z : characteristic_locus → Δ} (hE : siegel_uniformization_1 E) (h : Indep E Z) (e : Δ → Γ ≃ Γ) :
    ∃ g : residue_coordinate_space, prime_power_lift_condition_reindex g E = (fun ω => e (Z ω) (E ω)) ∧ prime_power_lift_condition_reindex g Z = Z :=
  let ⟨hu, hi⟩ := h.finite_polynomial_system_estimate hE e
  FiniteMeasureModels.weight_three_modular_form_comparison (h.1.exi_114 h.2.1) (hi.1.exi_114 hi.2.1) (FiniteMeasureModels.joint_law_eq_of_uniform_indep h hi (FiniteMeasureModels.uniformizations_equivalent hE hu) fun _ => rfl)

theorem Renaming.reindex_eq_self_of_depends_on {g : residue_coordinate_space} {I J : Finset prime_measure_index} (h : Renaming g.1 I) (hd : Disjoint I J) {Z : characteristic_locus → Γ}
    (int_109 : DependsOn Z (J : Set prime_measure_index)) : prime_power_lift_condition_reindex g Z = Z :=
  funext fun ω => int_109 fun n hn => coefficient_order_condition.uniform_criterion_iff_congruent.1 (h.exi_104.1 ω) n (Finset.disjoint_right.1 hd hn)

namespace FiniteMeasureModels
theorem coordinate_perm_symm_apply (τ : ℕ → Equiv.Perm ℕ) (ω : characteristic_locus) (n : prime_measure_index) : (coordinatewise_perm τ).symm ω n = ω (permute_prime_index τ n) := rfl

theorem coordinate_perm_symm {τ : ℕ → Equiv.Perm ℕ} (inv : ∀ n, permute_prime_index τ (permute_prime_index τ n) = n) : (coordinatewise_perm τ).symm = coordinatewise_perm τ := by
  have : ∀ k m, (τ k).symm m = τ k m := fun k m =>
    (τ k).symm_apply_eq.2 (congrArg Prod.snd (inv (k, m))).symm
  exact Equiv.ext fun ω => funext fun n =>
    congrArg (fun m : ℕ => (show Fin (n.1 + 2) from ω (n.1, m))) (this n.1 n.2).symm

theorem renaming_of_fixed_complement {τ : ℕ → Equiv.Perm ℕ} (inv : ∀ n, permute_prime_index τ (permute_prime_index τ n) = n) {S : Finset prime_measure_index}
    (fix : ∀ n ∉ S, permute_prime_index τ n = n) : Renaming (coordinatewise_perm τ) S := by
  rw [← coordinate_perm_symm inv]
  refine ⟨fun ω => coefficient_order_condition.uniform_criterion_iff_congruent.2 fun n hn => ?_, fun ω ω' e => coefficient_order_condition.invariant_pair_approximation_iff.2 fun n hn => ?_⟩
  · exact congrArg (fun m : ℕ => (show Fin (n.1 + 2) from ω (n.1, m))) (congrArg Prod.snd (fix n hn))
  · refine coefficient_order_condition.invariant_pair_approximation_iff.1 e (permute_prime_index τ n) (by_contra fun hn' => hn' ?_)
    rwa [← fix _ hn', inv]
end FiniteMeasureModels

theorem residue_index_sets_compatible.renaming {g : residue_coordinate_space} {I I' : Finset prime_measure_index} (h : residue_index_sets_compatible g I I') : Renaming g.1 (I ∪ I') ∧ g * g = 1 := by
  obtain ⟨τ, hg, inv, -, fix⟩ := h
  refine ⟨hg ▸ FiniteMeasureModels.renaming_of_fixed_complement inv fun n hn => ?_, Subtype.ext (Equiv.ext fun ω => ?_)⟩
  · rw [Finset.mem_union, not_or] at hn
    exact fix n hn.1 hn.2
  · change g.1 (g.1 ω) = ω
    rw [hg]
    nth_rw 1 [← FiniteMeasureModels.coordinate_perm_symm inv]
    exact (coordinatewise_perm τ).symm_apply_apply ω

theorem exists_disjoint_translate (I J : Finset prime_measure_index) : ∃ (g : residue_coordinate_space) (I' : Finset prime_measure_index), Disjoint I' (I ∪ J) ∧ residue_index_sets_compatible g I I' := by
  obtain ⟨σ, size, sq, disjoint_span_image_1, fix⟩ := exists_negating_reindexing I J
  have inv : ∀ n, σ (σ n) = n := fun n => congrArg (fun p : Equiv.Perm prime_measure_index => p n) sq
  have pair : ∀ n : prime_measure_index, ((n.1, (σ n).2) : prime_measure_index) = σ n := fun n => Prod.ext (size n).symm rfl
  let τ : ℕ → Equiv.Perm ℕ := fun k => Function.Involutive.toPerm (fun m => (σ (k, m)).2) fun m =>
    (congrArg (fun n => (σ n).2) (pair (k, m))).trans (congrArg Prod.snd (inv (k, m)))
  have hτ : permute_prime_index τ = σ := funext pair
  have inv' : ∀ n, permute_prime_index τ (permute_prime_index τ n) = n := hτ ▸ inv
  refine ⟨⟨coordinatewise_perm τ, _, FiniteMeasureModels.renaming_of_fixed_complement inv' (hτ ▸ fix)⟩, I.image σ, Finset.union_comm J I ▸ disjoint_span_image_1,
    τ, rfl, inv', by rw [hτ], fun n hn hn' => ?_⟩
  rw [hτ]
  exact fix n fun h => (Finset.mem_union.1 h).elim hn hn'

theorem residue_index_sets_compatible.depends_on_residue_reindex {g : residue_coordinate_space} {I I' J : Finset prime_measure_index} (h : residue_index_sets_compatible g I I') (blo_104 : Disjoint J (I ∪ I')) {Z : characteristic_locus → Γ}
    (int_109 : DependsOn Z ((J ∪ I : Finset prime_measure_index) : Set prime_measure_index)) :
    DependsOn (prime_power_lift_condition_reindex g Z) ((J ∪ I' : Finset prime_measure_index) : Set prime_measure_index) := by
  obtain ⟨τ, hg, -, image, fix⟩ := h
  intro ω ω' e
  refine int_109 fun n hn => ?_
  rw [hg, FiniteMeasureModels.coordinate_perm_symm_apply, FiniteMeasureModels.coordinate_perm_symm_apply]
  refine e (permute_prime_index τ n) (Finset.mem_union.2 ((Finset.mem_union.1 hn).imp (fun hn => ?_) fun hn => ?_))
  · have := Finset.disjoint_left.1 blo_104 hn
    rw [Finset.mem_union, not_or] at this
    rwa [fix n this.1 this.2]
  · exact image ▸ Finset.mem_image_of_mem _ hn

namespace FiniteMeasureModels
theorem exists_disjoint_dependency_set {Z : characteristic_locus → Γ} (h : Loc Z) (J : Finset prime_measure_index) :
    ∃ (g : residue_coordinate_space) (I' : Finset prime_measure_index), Disjoint J I' ∧ DependsOn (prime_power_lift_condition_reindex g Z) (I' : Set prime_measure_index) := by
  obtain ⟨I, hI⟩ := h
  obtain ⟨g, I', hd, hg⟩ := exists_disjoint_translate I J
  refine ⟨g, I', (hd.mono_right Finset.subset_union_right).symm, ?_⟩
  simpa using hg.depends_on_residue_reindex (J := ∅) (Finset.disjoint_empty_left _) (Z := Z) (by simpa using hI)
end FiniteMeasureModels

theorem joint_observable_condition.exists_reindex_disjoint_dependencies {σ : Type} [Fintype σ] {Γ : σ → Type} {Z : ∀ α, characteristic_locus → Γ α} (h : joint_observable_condition Z) :
    ∃ (g : residue_coordinate_space) (I : σ → Finset prime_measure_index), Pairwise (fun α β => Disjoint (I α) (I β)) ∧
      ∀ α, DependsOn (prime_power_lift_condition_reindex g (Z α)) (I α : Set prime_measure_index) := by
  obtain ⟨I, hI⟩ := Loc.wei_100 h.1
  let c : σ → ℕ := fun α => Fintype.equivFin σ α
  have inj : Function.Injective c := Fin.val_injective.comp (Fintype.equivFin σ).injective
  choose k exists_integral_tuple_of_valuation_bound _ _ using fun α => exists_configuration_permutation (c α) I
  have disjoint_span_image_1 : Pairwise fun α β => Disjoint (I.image (prime_measure_index.exists_map_of_aeval_eq_zero_iff (c α))) (I.image (prime_measure_index.exists_map_of_aeval_eq_zero_iff (c β))) := fun α β ne =>
    Finset.disjoint_left.2 fun n hn hn' => by
      obtain ⟨m, -, rfl⟩ := Finset.mem_image.1 hn
      obtain ⟨m', -, e⟩ := Finset.mem_image.1 hn'
      exact ne (inj (prime_measure_index.initial_term_injective e).1).symm
  have dep : ∀ α, DependsOn (prime_power_lift_condition_reindex (k α) (Z α)) (I.image (prime_measure_index.exists_map_of_aeval_eq_zero_iff (c α)) : Finset prime_measure_index) := fun α => by
    rw [depends_on_iff_kernel_condition, RelationTerm.power_series_evaluation_condition, ← exists_integral_tuple_of_valuation_bound α, ker_reindex_eq_move, RelationTerm.move_le_move_iff]
    exact depends_on_iff_kernel_condition.1 fun _ _ e => congrFun (hI e) α
  have ind := FiniteMeasureModels.independent_of_disjoint_dependencies dep disjoint_span_image_1
  obtain ⟨g, hg⟩ := conj' (Loc.wei_100 h.1) (Loc.wei_100 ind.1) fun a => by
    simp only [funext_iff]
    rw [h.2, ind.2]
    exact Finset.prod_congr rfl fun α _ => (FiniteMeasureModels.residue_compatible_of_local (h.1 α) (k α) (a α)).symm
  refine ⟨g, _, disjoint_span_image_1, fun α => ?_⟩
  have : prime_power_lift_condition_reindex g (Z α) = prime_power_lift_condition_reindex (k α) (Z α) := funext fun ω => congrFun (congrFun hg ω) α
  exact this ▸ dep α

end Ari_102.PrimeLocalAnalysis
