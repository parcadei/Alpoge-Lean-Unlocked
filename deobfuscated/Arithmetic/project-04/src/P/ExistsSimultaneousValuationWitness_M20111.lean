module

public import Mathlib
import P.LeTopOfMem_M99453

@[expose] public section

namespace Ari_102.FiniteSupportGroup

variable {A B : Type*}

noncomputable def exists_simultaneous_valuation_witness (c : A → B →₀ ℤ) (n : A →₀ ℕ) : B →₀ ℤ := n.sum fun a k => k • c a

private noncomputable def local_exponent_sum_sub_correction (γ : A → ℝ) (n : A →₀ ℕ) : ℝ := n.sum fun a k => (k : ℝ) * γ a

private theorem weierstrass_operator_add (c : A → B →₀ ℤ) (n n' : A →₀ ℕ) : exists_simultaneous_valuation_witness c (n + n') = exists_simultaneous_valuation_witness c n + exists_simultaneous_valuation_witness c n' :=
  Finsupp.sum_add_index' (fun _ => zero_smul _ _) fun _ _ _ => add_smul _ _ _

private theorem eval_single_eq_coordinate (c : A → B →₀ ℤ) (a : A) (k : ℕ) : exists_simultaneous_valuation_witness c (Finsupp.single a k) = k • c a :=
  Finsupp.sum_single_index (zero_smul _ _)

private theorem weighted_bound_add_degree (γ : A → ℝ) (n n' : A →₀ ℕ) : local_exponent_sum_sub_correction γ (n + n') = local_exponent_sum_sub_correction γ n + local_exponent_sum_sub_correction γ n' :=
  Finsupp.sum_add_index' (by simp) (by simp [add_mul])

private theorem weight_single_4 (γ : A → ℝ) (a : A) (k : ℕ) : local_exponent_sum_sub_correction γ (Finsupp.single a k) = k * γ a :=
  Finsupp.sum_single_index (by simp)

private noncomputable def finsupp_additive_extension (c : A → B →₀ ℤ) : (A →₀ ℕ) →+ (B →₀ ℤ) where
  toFun := exists_simultaneous_valuation_witness c
  map_zero' := Finsupp.sum_zero_index
  map_add' := weierstrass_operator_add c

private noncomputable def weighted_degree_hom (γ : A → ℝ) : (A →₀ ℕ) →+ ℝ where
  toFun := local_exponent_sum_sub_correction γ
  map_zero' := Finsupp.sum_zero_index
  map_add' := weighted_bound_add_degree γ

private theorem valuation_witness_surjective {c : A → B →₀ ℤ} (pos : ∀ b, ∃ n, exists_simultaneous_valuation_witness c n = Finsupp.single b 1)
    (neg : ∀ b, ∃ n, exists_simultaneous_valuation_witness c n = -Finsupp.single b 1) (v : B →₀ ℤ) : ∃ n, exists_simultaneous_valuation_witness c n = v := by
  change v ∈ AddMonoidHom.mrange (finsupp_additive_extension c)
  induction v using Finsupp.induction_linear with
  | zero => exact zero_mem _
  | add v w wed_100 hw => exact add_mem wed_100 hw
  | single b k =>
    obtain ⟨m, rfl | rfl⟩ := k.eq_nat_or_neg
    · simpa using nsmul_mem (show _ ∈ AddMonoidHom.mrange (finsupp_additive_extension c) from pos b) m
    · simpa using nsmul_mem (show _ ∈ AddMonoidHom.mrange (finsupp_additive_extension c) from neg b) m

private theorem add_hom_eq_sum_single (F : (B →₀ ℤ) →+ ℝ) (v : B →₀ ℤ) :
    F v = v.sum fun b k => (k : ℝ) * F (Finsupp.single b 1) := by
  conv_lhs => rw [← v.sum_single, map_finsuppSum]
  refine Finsupp.sum_congr fun b _ => ?_
  rw [← zsmul_eq_mul, ← map_zsmul, Finsupp.smul_single, smul_eq_mul, mul_one]

section Symmetry

variable {G : Type*} [Group G]

private noncomputable def move {X R : Type*} [MulAction G X] [AddCommMonoid R] (g : G) : (X →₀ R) →+ (X →₀ R) :=
  Finsupp.mapDomain.addMonoidHom (g • ·)

private theorem move_single {X R : Type*} [MulAction G X] [AddCommMonoid R] (g : G) (x : X) (r : R) :
    move g (Finsupp.single x r) = Finsupp.single (g • x) r :=
  Finsupp.mapDomain_single

private noncomputable def trace {X R : Type*} [MulAction G X] [AddCommMonoid R] (H : Subgroup G) [Fintype H] :
    (X →₀ R) →+ (X →₀ R) :=
  ∑ h : H, move (h : G)

private theorem trace_eq_sum_move {X R : Type*} [MulAction G X] [AddCommMonoid R] (H : Subgroup G) [Fintype H]
    (v : X →₀ R) : trace H v = ∑ h : H, move (h : G) v :=
  AddMonoidHom.finsetSum_apply _ _ _

variable [MulAction G B]

private noncomputable def arithmetic_and_polynomial_implications (B : Type*) [MulAction G B] (s : Set G) : AddSubgroup (B →₀ ℤ) :=
  AddSubgroup.closure {v | ∃ g ∈ s, ∃ b : B, v = Finsupp.single (g • b) 1 - Finsupp.single b 1}

private theorem arithmetic_bound_mono_2 {s t : Set G} (hst : s ⊆ t) : arithmetic_and_polynomial_implications B s ≤ arithmetic_and_polynomial_implications B t :=
  AddSubgroup.closure_mono fun _ ⟨g, hg, h⟩ => ⟨g, hst hg, h⟩

private theorem trace_eq_zero_of_support_subset {s : Set G} {H : Subgroup G} [Fintype H] (hs : s ⊆ H) {v : B →₀ ℤ}
    (wed_100 : v ∈ arithmetic_and_polynomial_implications B s) : trace H v = 0 := by
  refine (AddSubgroup.closure_le (trace H).ker).2 ?_ wed_100
  rintro _ ⟨g, hg, b, rfl⟩
  have hshift : trace H (Finsupp.single (g • b) (1 : ℤ)) = trace H (Finsupp.single b 1) := by
    simp only [trace_eq_sum_move, move_single]
    exact Fintype.sum_equiv (Equiv.mulRight (⟨g, hs hg⟩ : H)) _ _ fun h => by simp [mul_smul]
  simp [map_sub, hshift]

variable [MulAction G A]

private theorem move_row_eq {c : A → B →₀ ℤ} (hc : ∀ (g : G) a b, c (g • a) (g • b) = c a b) (g : G) (a : A) :
    move g (c a) = c (g • a) := by
  ext b
  obtain ⟨b, rfl⟩ := MulAction.surjective g b
  rw [hc]
  exact Finsupp.mapDomain_apply_of_injective (MulAction.injective g) _ _

private theorem valuation_witness_move {c : A → B →₀ ℤ} (hc : ∀ (g : G) a b, c (g • a) (g • b) = c a b) (g : G)
    (n : A →₀ ℕ) : exists_simultaneous_valuation_witness c (move g n) = move g (exists_simultaneous_valuation_witness c n) := by
  induction n using Finsupp.induction_linear with
  | zero => simp [exists_simultaneous_valuation_witness]
  | add n n' hn hn' => simp only [map_add, weierstrass_operator_add, hn, hn']
  | single a k => rw [move_single, eval_single_eq_coordinate, eval_single_eq_coordinate, map_nsmul, move_row_eq hc]

omit [MulAction G B] in
private theorem weighted_bound_move {γ : A → ℝ} (hγ : ∀ (g : G) a, γ (g • a) = γ a) (g : G) (n : A →₀ ℕ) :
    local_exponent_sum_sub_correction γ (move g n) = local_exponent_sum_sub_correction γ n := by
  induction n using Finsupp.induction_linear with
  | zero => simp
  | add n n' hn hn' => simp only [map_add, weighted_bound_add_degree, hn, hn']
  | single a k => rw [move_single, weight_single_4, weight_single_4, hγ]

private theorem finite_subgroup_weight_bound {c : A → B →₀ ℤ} {γ : A → ℝ}
    (hc : ∀ (g : G) a b, c (g • a) (g • b) = c a b) (hγ : ∀ (g : G) a, γ (g • a) = γ a)
    (iterate_fixes_affine_lift : ∀ n : A →₀ ℕ, exists_simultaneous_valuation_witness c n = 0 → local_exponent_sum_sub_correction γ n ≤ 0)
    {s : Set G} {H : Subgroup G} [Fintype H] (hs : s ⊆ H) {n : A →₀ ℕ} (hn : exists_simultaneous_valuation_witness c n ∈ arithmetic_and_polynomial_implications B s) :
    local_exponent_sum_sub_correction γ n ≤ 0 := by
  have h_loc_22623 : exists_simultaneous_valuation_witness c (trace H n) = 0 := by
    rw [← trace_eq_zero_of_support_subset hs hn, trace_eq_sum_move, trace_eq_sum_move]
    exact (map_sum (finsupp_additive_extension c) _ _).trans (Finset.sum_congr rfl fun h _ => valuation_witness_move hc h n)
  have h_loc_4271 : local_exponent_sum_sub_correction γ (trace H n) = Fintype.card H * local_exponent_sum_sub_correction γ n := by
    rw [trace_eq_sum_move, ← nsmul_eq_mul, ← Finset.card_univ, ← Finset.sum_const]
    exact (map_sum (weighted_degree_hom γ) _ _).trans (Finset.sum_congr rfl fun h _ => weighted_bound_move hγ h n)
  have hcard : (0 : ℝ) < Fintype.card H := Nat.cast_pos.2 Fintype.card_pos
  exact nonpos_of_mul_nonpos_right (h_loc_4271 ▸ iterate_fixes_affine_lift _ h_loc_22623) hcard

omit [MulAction G A] in
private noncomputable def weighted_orbit_add_submonoid (G : Type*) [Group G] [MulAction G B] (c : A → B →₀ ℤ) (γ : A → ℝ) :
    AddSubmonoid ((B →₀ ℤ) × ℝ) where
  carrier := {x | ∃ (s : Finset G) (n : A →₀ ℕ), exists_simultaneous_valuation_witness c n - x.1 ∈ arithmetic_and_polynomial_implications B (s : Set G) ∧ local_exponent_sum_sub_correction γ n = x.2}
  zero_mem' := ⟨∅, 0, by simp [exists_simultaneous_valuation_witness], by simp [local_exponent_sum_sub_correction]⟩
  add_mem' := by
    classical
    rintro x y ⟨s, n, hn, hn'⟩ ⟨t, m, hm, hm'⟩
    refine ⟨s ∪ t, n + m, ?_, by rw [weighted_bound_add_degree, hn', hm', Prod.snd_add]⟩
    rw [weierstrass_operator_add, Prod.fst_add, add_sub_add_comm, Finset.coe_union]
    exact add_mem (arithmetic_bound_mono_2 Set.subset_union_left hn) (arithmetic_bound_mono_2 Set.subset_union_right hm)

omit [MulAction G A] in
private theorem witness_pair_mem (c : A → B →₀ ℤ) (γ : A → ℝ) (n : A →₀ ℕ) :
    (exists_simultaneous_valuation_witness c n, local_exponent_sum_sub_correction γ n) ∈ weighted_orbit_add_submonoid G c γ :=
  ⟨∅, n, by simp, rfl⟩

omit [MulAction G A] in
private theorem single_sub_translate_mem (c : A → B →₀ ℤ) (γ : A → ℝ) (g : G) (b : B) :
    (Finsupp.single b 1 - Finsupp.single (g • b) 1, (0 : ℝ)) ∈ weighted_orbit_add_submonoid G c γ :=
  ⟨{g}, 0, AddSubgroup.subset_closure ⟨g, by simp, b, by simp [exists_simultaneous_valuation_witness]⟩, by simp [local_exponent_sum_sub_correction]⟩

end Symmetry

theorem locally_finite_action_bound {G : Type*} [Group G] [MulAction G A] [MulAction G B]
    (hG : ∀ s : Finset G, Finite (Subgroup.closure (s : Set G)))
    (c : A → B →₀ ℤ) (γ : A → ℝ)
    (hc : ∀ (g : G) a b, c (g • a) (g • b) = c a b) (hγ : ∀ (g : G) a, γ (g • a) = γ a)
    (iterate_fixes_affine_lift : ∀ n : A →₀ ℕ, exists_simultaneous_valuation_witness c n = 0 → (n.sum fun a k => (k : ℝ) * γ a) ≤ 0)
    (pos : ∀ b, ∃ n, exists_simultaneous_valuation_witness c n = Finsupp.single b 1) (neg : ∀ b, ∃ n, exists_simultaneous_valuation_witness c n = -Finsupp.single b 1) :
    ∃ f : B → ℝ, (∀ a, γ a ≤ (c a).sum fun b k => (k : ℝ) * f b) ∧ ∀ (g : G) b, f (g • b) = f b := by
  have h_loc_4271 : is_admissible_submonoid (weighted_orbit_add_submonoid G c γ) := by
    rintro t ⟨s, n, hn, rfl⟩
    have := hG s
    have := Fintype.ofFinite (Subgroup.closure (s : Set G))
    exact finite_subgroup_weight_bound hc hγ iterate_fixes_affine_lift Subgroup.subset_closure (by simpa using hn)
  have szp_100 : ∀ v, ∃ t, (v, t) ∈ weighted_orbit_add_submonoid G c γ := fun v => by
    obtain ⟨n, rfl⟩ := valuation_witness_surjective pos neg v
    exact ⟨_, witness_pair_mem c γ n⟩
  obtain ⟨F, hF⟩ := h_loc_4271.prime_family_matrix_estimate_1 szp_100
  have h_loc_14014 : ∀ (g : G) b, F (Finsupp.single (g • b) 1) ≤ F (Finsupp.single b 1) := fun g b => by
    simpa using hF _ _ (single_sub_translate_mem c γ g b)
  refine ⟨fun b => F (Finsupp.single b 1), fun a => ?_, fun g b => le_antisymm (h_loc_14014 g b) ?_⟩
  · rw [← add_hom_eq_sum_single]
    simpa [eval_single_eq_coordinate, weight_single_4] using hF _ _ (witness_pair_mem c γ (Finsupp.single a 1))
  · simpa using h_loc_14014 g⁻¹ (g • b)

end Ari_102.FiniteSupportGroup
