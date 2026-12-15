module

public import P.TrivialInductionEqFixedCount_M46071
public import P.ExistsPrimeDvdEval_M88916
public import P.SubgroupTrivialCharacterNat_M08779
public import P.EqOneOfCoprimePowEqOne_M32475
public import P.ExistsSubgroupOfFiniteFamily_M00541

@[expose] public section

namespace ExtendedRiemannHypothesis_1

open scoped Classical

open Module

namespace FiniteSubgroupCounts

variable {G : Type*} [Group G] [Fintype G]

noncomputable def subgroup_weight (H : Subgroup G) (g : G) : ℤ :=
  ((subgroup_trivial_character_nat H g).choose : ℤ)

theorem subgroup_count_cast_eq_character (H : Subgroup G) (g : G) : ((subgroup_weight H g : ℤ) : ℂ) = subgroup_character_value_1 H 1 g := by
  rw [subgroup_weight, Int.cast_natCast]
  exact (subgroup_trivial_character_nat H g).choose_spec.symm

def exists_finite_bihomogeneous_relations (G : Type*) [Group G] [Fintype G] : Set (G → ℤ) :=
  {f | ∃ H : Subgroup G, group_prime_condition H ∧ f = subgroup_weight H}

theorem subgroup_condition_mono {H L : Subgroup G} (hH : group_prime_condition H) (hL : L ≤ H) :
    group_prime_condition L :=
  group_prime_condition.prime_norm_descends_to_quotient (hH.exists_subgroup_of_finite_family (L.subgroupOf H))
    (Subgroup.subgroupOfEquivOfLe hL).toMonoidHom (Subgroup.subgroupOfEquivOfLe hL).surjective

theorem sum_subgroup_functions_mem_closure {ι : Type} [Fintype ι] (L : ι → Subgroup G)
    (hL : ∀ i, group_prime_condition (L i)) : (∑ i, subgroup_weight (L i)) ∈ AddSubgroup.closure (exists_finite_bihomogeneous_relations G) :=
  sum_mem fun i _ => AddSubgroup.subset_closure ⟨L i, hL i, rfl⟩

theorem mul_mem_add_closure_1 {a b : G → ℤ} (ha : a ∈ exists_finite_bihomogeneous_relations G) (hb : b ∈ exists_finite_bihomogeneous_relations G) :
    a * b ∈ AddSubgroup.closure (exists_finite_bihomogeneous_relations G) := by
  obtain ⟨H, hH, rfl⟩ := ha
  obtain ⟨K, -, rfl⟩ := hb
  obtain ⟨ι, _, L, h_le_1965, height_bound_prod⟩ := mul_subgroup_character H K
  have key : subgroup_weight H * subgroup_weight K = ∑ i, subgroup_weight (L i) := by
    funext g
    apply Int.cast_injective (α := ℂ)
    simp only [Pi.mul_apply, Finset.sum_apply, Int.cast_mul, Int.cast_sum, subgroup_count_cast_eq_character]
    exact height_bound_prod g
  rw [key]
  exact sum_subgroup_functions_mem_closure L fun i => subgroup_condition_mono hH (h_le_1965 i)

theorem mul_mem_additive_closure {a b : G → ℤ} (ha : a ∈ AddSubgroup.closure (exists_finite_bihomogeneous_relations G))
    (hb : b ∈ AddSubgroup.closure (exists_finite_bihomogeneous_relations G)) : a * b ∈ AddSubgroup.closure (exists_finite_bihomogeneous_relations G) := by
  have hgen : ∀ x ∈ exists_finite_bihomogeneous_relations G, ∀ y ∈ AddSubgroup.closure (exists_finite_bihomogeneous_relations G),
      x * y ∈ AddSubgroup.closure (exists_finite_bihomogeneous_relations G) := by
    intro x hx y hy
    induction hy using AddSubgroup.closure_induction with
    | mem y hy => exact mul_mem_add_closure_1 hx hy
    | zero => rw [mul_zero]; exact zero_mem _
    | add y z _ _ hy hz => rw [mul_add]; exact add_mem hy hz
    | neg y _ hy => rw [mul_neg]; exact neg_mem hy
  induction ha using AddSubgroup.closure_induction with
  | mem x hx => exact hgen x hx b hb
  | zero => rw [zero_mul]; exact zero_mem _
  | add x z _ _ hx hz => rw [add_mul]; exact add_mem hx hz
  | neg x _ hx => rw [neg_mul]; exact neg_mem hx

theorem one_mem_subgroup_function_closure : (1 : G → ℤ) ∈ AddSubgroup.closure (exists_finite_bihomogeneous_relations G) := by
  by_contra h1
  obtain ⟨x, p, hp, hdvd⟩ :=
    exists_prime_dvd_eval (AddSubgroup.closure (exists_finite_bihomogeneous_relations G)) (fun a ha b hb => mul_mem_additive_closure ha hb) h1
  obtain ⟨H, m, hH, hm, projection_intertwines_matrix⟩ := exists_subgroup_character_prime_to_degree x p hp
  have hmem : subgroup_weight H ∈ AddSubgroup.closure (exists_finite_bihomogeneous_relations G) :=
    AddSubgroup.subset_closure ⟨H, hH, rfl⟩
  have com_102 : subgroup_weight H x = m := by
    apply Int.cast_injective (α := ℂ)
    rw [subgroup_count_cast_eq_character, hm]
    exact (Int.cast_natCast m).symm
  have hpx := hdvd _ hmem
  rw [com_102] at hpx
  exact projection_intertwines_matrix (Int.natCast_dvd_natCast.mp hpx)

theorem exists_bounded_product_sum {f : G → ℤ} (hf : f ∈ AddSubgroup.closure (exists_finite_bihomogeneous_relations G)) :
    ∃ (ι : Type) (_ : Fintype ι) (H : ι → Subgroup G) (a : ι → ℤ), (∀ i, group_prime_condition (H i)) ∧
      ∀ g : G, ∑ i, (a i : ℂ) * subgroup_character_value_1 (H i) 1 g = f g := by
  induction hf using AddSubgroup.closure_induction with
  | mem f hf =>
    obtain ⟨H, hH, rfl⟩ := hf
    exact ⟨Unit, inferInstance, fun _ => H, fun _ => 1, fun _ => hH,
      fun g => by simp [subgroup_count_cast_eq_character]⟩
  | zero =>
    exact ⟨Empty, inferInstance, Empty.elim, Empty.elim, fun i => i.elim, fun g => by simp⟩
  | add f₁ f₂ _ _ h₁ h₂ =>
    obtain ⟨ι₁, _, H₁, a₁, hq₁, hs₁⟩ := h₁
    obtain ⟨ι₂, _, H₂, a₂, hq₂, hs₂⟩ := h₂
    refine ⟨ι₁ ⊕ ι₂, inferInstance, Sum.elim H₁ H₂, Sum.elim a₁ a₂, fun i => ?_, fun g => ?_⟩
    · rcases i with i | i
      exacts [hq₁ i, hq₂ i]
    · rw [Fintype.sum_sum_type]
      refine (congrArg₂ (· + ·) (hs₁ g) (hs₂ g)).trans ?_
      rw [Pi.add_apply, Int.cast_add]
  | neg f _ h =>
    obtain ⟨ι, _, H, a, hq, hs⟩ := h
    refine ⟨ι, inferInstance, H, fun i => -a i, hq, fun g => ?_⟩
    rw [Pi.neg_apply, Int.cast_neg, ← hs g, ← Finset.sum_neg_distrib]
    simp

end FiniteSubgroupCounts

theorem exists_induced_trivial_decomposition (G : Type*) [Group G] [Fintype G] :
    ∃ (ι : Type) (_ : Fintype ι) (H : ι → Subgroup G) (a : ι → ℤ), (∀ i, group_prime_condition (H i)) ∧
      ∀ g : G, ∑ i, (a i : ℂ) * subgroup_character_value_1 (H i) 1 g = 1 := by
  obtain ⟨ι, hι, H, a, hq, hs⟩ :=
    FiniteSubgroupCounts.exists_bounded_product_sum (FiniteSubgroupCounts.one_mem_subgroup_function_closure (G := G))
  exact ⟨ι, hι, H, a, hq, fun g => by rw [hs g]; simp⟩

end ExtendedRiemannHypothesis_1
