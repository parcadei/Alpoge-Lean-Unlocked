module

public import Mathlib
import P.LeTopOfMem_M99453

@[expose] public section

namespace Ari_102.FiniteSupportGroup

variable {A B : Type*}

noncomputable def exists_simultaneous_valuation_witness (c : A → B →₀ ℤ) (n : A →₀ ℕ) : B →₀ ℤ := n.sum fun a k => k • c a

private noncomputable def local_exponent_sum_sub_correction (γ : A → ℝ) (n : A →₀ ℕ) : ℝ := n.sum fun a k => (k : ℝ) * γ a

private theorem weierstrass_operator_add (c : A → B →₀ ℤ) (n n' : A →₀ ℕ) :
    exists_simultaneous_valuation_witness c (n + n') = exists_simultaneous_valuation_witness c n + exists_simultaneous_valuation_witness c n' :=
  Finsupp.sum_add_index' (fun _ => zero_smul _ _) fun _ _ _ => add_smul _ _ _

private theorem eval_single_eq_coordinate (c : A → B →₀ ℤ) (a : A) (k : ℕ) :
    exists_simultaneous_valuation_witness c (Finsupp.single a k) = k • c a :=
  Finsupp.sum_single_index (zero_smul _ _)

private theorem weighted_bound_add_degree (γ : A → ℝ) (n n' : A →₀ ℕ) : local_exponent_sum_sub_correction γ (n + n') = local_exponent_sum_sub_correction γ n + local_exponent_sum_sub_correction γ n' :=
  Finsupp.sum_add_index' (fun _ => by simp) fun _ _ _ => by push_cast; ring

private theorem weight_single_4 (γ : A → ℝ) (a : A) (k : ℕ) :
    local_exponent_sum_sub_correction γ (Finsupp.single a k) = k * γ a :=
  Finsupp.sum_single_index (by simp)

private noncomputable def finsupp_additive_extension (c : A → B →₀ ℤ) : (A →₀ ℕ) →+ (B →₀ ℤ) := .mk' _ (weierstrass_operator_add c)

private noncomputable def weighted_degree_hom (γ : A → ℝ) : (A →₀ ℕ) →+ ℝ := .mk' _ (weighted_bound_add_degree γ)

private theorem valuation_witness_zero (c : A → B →₀ ℤ) : exists_simultaneous_valuation_witness c 0 = 0 := Finsupp.sum_zero_index

private theorem valuation_witness_surjective {c : A → B →₀ ℤ} (pos : ∀ b, ∃ n, exists_simultaneous_valuation_witness c n = Finsupp.single b 1)
    (neg : ∀ b, ∃ n, exists_simultaneous_valuation_witness c n = -Finsupp.single b 1) (v : B →₀ ℤ) : ∃ n, exists_simultaneous_valuation_witness c n = v := by
  change v ∈ AddMonoidHom.mrange (finsupp_additive_extension c)
  induction v using Finsupp.induction_linear with
  | zero => exact zero_mem _
  | add v w wed_100 hw => exact add_mem wed_100 hw
  | single b k =>
    obtain ⟨m, rfl | rfl⟩ := Int.eq_nat_or_neg k
    · simpa using nsmul_mem (show _ ∈ AddMonoidHom.mrange (finsupp_additive_extension c) from pos b) m
    · simpa using nsmul_mem (show _ ∈ AddMonoidHom.mrange (finsupp_additive_extension c) from neg b) m

private theorem add_hom_eq_sum_single (F : (B →₀ ℤ) →+ ℝ) (v : B →₀ ℤ) :
    F v = v.sum fun b k => (k : ℝ) * F (Finsupp.single b 1) := by
  induction v using Finsupp.induction_linear with
  | zero => simp
  | add v w wed_100 hw => simp [Finsupp.sum_add_index', add_mul, wed_100, hw]
  | single b k =>
    rw [Finsupp.sum_single_index (by simp), ← zsmul_eq_mul, ← map_zsmul, Finsupp.smul_single,
      smul_eq_mul, mul_one]

section Symmetry

variable {G : Type*} [Group G]

private noncomputable def move {X R : Type*} [MulAction G X] [AddCommMonoid R] (g : G) :
    (X →₀ R) →+ (X →₀ R) :=
  Finsupp.mapDomain.addMonoidHom (g • ·)

private theorem move_single {X R : Type*} [MulAction G X] [AddCommMonoid R] (g : G) (x : X)
    (r : R) : move g (Finsupp.single x r) = Finsupp.single (g • x) r :=
  Finsupp.mapDomain_single

variable [MulAction G B]

private noncomputable def arithmetic_and_polynomial_implications (B : Type*) [MulAction G B] (s : Set G) : AddSubgroup (B →₀ ℤ) :=
  AddSubgroup.closure {v | ∃ g ∈ s, ∃ b : B, v = Finsupp.single (g • b) 1 - Finsupp.single b 1}

private theorem arithmetic_bound_mono_2 {s t : Set G} (hst : s ⊆ t) : arithmetic_and_polynomial_implications B s ≤ arithmetic_and_polynomial_implications B t :=
  AddSubgroup.closure_mono fun _ ⟨g, hg, b, wed_100⟩ => ⟨g, hst hg, b, wed_100⟩

variable [MulAction G A]

private theorem move_row_eq {c : A → B →₀ ℤ} (hc : ∀ (g : G) a b, c (g • a) (g • b) = c a b)
    (g : G) (a : A) : move g (c a) = c (g • a) := by
  ext b
  obtain ⟨b, rfl⟩ := MulAction.surjective g b
  rw [hc]
  exact Finsupp.mapDomain_apply_of_injective (MulAction.injective g) _ _

private theorem valuation_witness_move {c : A → B →₀ ℤ} (hc : ∀ (g : G) a b, c (g • a) (g • b) = c a b)
    (g : G) (n : A →₀ ℕ) : exists_simultaneous_valuation_witness c (move g n) = move g (exists_simultaneous_valuation_witness c n) := by
  induction n using Finsupp.induction_linear <;>
    simp_all [valuation_witness_zero, weierstrass_operator_add, eval_single_eq_coordinate, move_single, move_row_eq hc]

omit [MulAction G B] in
private theorem weighted_bound_move {γ : A → ℝ} (hγ : ∀ (g : G) a, γ (g • a) = γ a) (g : G)
    (n : A →₀ ℕ) : local_exponent_sum_sub_correction γ (move g n) = local_exponent_sum_sub_correction γ n := by
  induction n using Finsupp.induction_linear <;> simp_all [weighted_bound_add_degree, weight_single_4, move_single]

private theorem finite_subgroup_weight_bound {c : A → B →₀ ℤ} {γ : A → ℝ}
    (hc : ∀ (g : G) a b, c (g • a) (g • b) = c a b) (hγ : ∀ (g : G) a, γ (g • a) = γ a)
    (iterate_fixes_affine_lift : ∀ n : A →₀ ℕ, exists_simultaneous_valuation_witness c n = 0 → local_exponent_sum_sub_correction γ n ≤ 0)
    {s : Set G} {H : Subgroup G} [Fintype H] (hs : s ⊆ H) {n : A →₀ ℕ}
    (hn : exists_simultaneous_valuation_witness c n ∈ arithmetic_and_polynomial_implications B s) : local_exponent_sum_sub_correction γ n ≤ 0 := by
  have hk : arithmetic_and_polynomial_implications B s ≤ (∑ h : H, move (h : G) : (B →₀ ℤ) →+ (B →₀ ℤ)).ker := by
    refine (AddSubgroup.closure_le _).2 ?_
    rintro _ ⟨g, hg, b, rfl⟩
    simp only [SetLike.mem_coe, AddMonoidHom.mem_ker, map_sub, sub_eq_zero,
      AddMonoidHom.finsetSum_apply, move_single]
    exact Fintype.sum_equiv (Equiv.mulRight ⟨g, hs hg⟩) _ _ fun h => by simp [mul_smul]
  have h := iterate_fixes_affine_lift (∑ h : H, move (h : G) n) <| by
    change finsupp_additive_extension c _ = 0
    simpa [map_sum, finsupp_additive_extension, valuation_witness_move hc] using hk hn
  change weighted_degree_hom γ _ ≤ 0 at h
  simp [map_sum, weighted_degree_hom, weighted_bound_move hγ] at h
  exact nonpos_of_mul_nonpos_right h (Nat.cast_pos.2 Fintype.card_pos)

omit [MulAction G A] in
private noncomputable def weighted_orbit_add_submonoid (G : Type*) [Group G] [MulAction G B] (c : A → B →₀ ℤ)
    (γ : A → ℝ) : AddSubmonoid ((B →₀ ℤ) × ℝ) where
  carrier := {x | ∃ (s : Finset G) (n : A →₀ ℕ), exists_simultaneous_valuation_witness c n - x.1 ∈ arithmetic_and_polynomial_implications B (s : Set G) ∧
    local_exponent_sum_sub_correction γ n = x.2}
  zero_mem' := ⟨∅, 0, by simp [valuation_witness_zero], Finsupp.sum_zero_index⟩
  add_mem' := by
    classical
    rintro ⟨v, t⟩ ⟨w, u⟩ ⟨s, n, hn, hg⟩ ⟨s', m, hm, hg'⟩
    refine ⟨s ∪ s', n + m, ?_, by rw [weighted_bound_add_degree, hg, hg']; rfl⟩
    rw [weierstrass_operator_add, Prod.fst_add, add_sub_add_comm]
    exact add_mem (arithmetic_bound_mono_2 (Finset.coe_subset.2 Finset.subset_union_left) hn)
      (arithmetic_bound_mono_2 (Finset.coe_subset.2 Finset.subset_union_right) hm)

omit [MulAction G A] in
private theorem witness_pair_mem (c : A → B →₀ ℤ) (γ : A → ℝ) (n : A →₀ ℕ) :
    (exists_simultaneous_valuation_witness c n, local_exponent_sum_sub_correction γ n) ∈ weighted_orbit_add_submonoid G c γ :=
  ⟨∅, n, by simp, rfl⟩

omit [MulAction G A] in
private theorem single_sub_translate_mem (c : A → B →₀ ℤ) (γ : A → ℝ) (g : G) (b : B) :
    (Finsupp.single b 1 - Finsupp.single (g • b) 1, (0 : ℝ)) ∈ weighted_orbit_add_submonoid G c γ :=
  ⟨{g}, 0, by
    simp only [valuation_witness_zero, zero_sub, neg_sub]
    exact AddSubgroup.subset_closure ⟨g, by simp, b, rfl⟩, Finsupp.sum_zero_index⟩

end Symmetry

theorem locally_finite_action_bound {G : Type*} [Group G] [MulAction G A] [MulAction G B]
    (hG : ∀ s : Finset G, Finite (Subgroup.closure (s : Set G)))
    (c : A → B →₀ ℤ) (γ : A → ℝ)
    (hc : ∀ (g : G) a b, c (g • a) (g • b) = c a b) (hγ : ∀ (g : G) a, γ (g • a) = γ a)
    (iterate_fixes_affine_lift : ∀ n : A →₀ ℕ, exists_simultaneous_valuation_witness c n = 0 → (n.sum fun a k => (k : ℝ) * γ a) ≤ 0)
    (pos : ∀ b, ∃ n, exists_simultaneous_valuation_witness c n = Finsupp.single b 1)
    (neg : ∀ b, ∃ n, exists_simultaneous_valuation_witness c n = -Finsupp.single b 1) :
    ∃ f : B → ℝ, (∀ a, γ a ≤ (c a).sum fun b k => (k : ℝ) * f b) ∧
      ∀ (g : G) b, f (g • b) = f b := by
  classical
  have h_loc_10427 : is_admissible_submonoid (weighted_orbit_add_submonoid G c γ) := by
    rintro t ⟨s, n, hn, rfl⟩
    have := @Fintype.ofFinite _ (hG s)
    exact finite_subgroup_weight_bound hc hγ iterate_fixes_affine_lift Subgroup.subset_closure (by simpa using hn)
  obtain ⟨F, hF⟩ := h_loc_10427.prime_family_matrix_estimate_1 fun v => by
    obtain ⟨n, rfl⟩ := valuation_witness_surjective pos neg v
    exact ⟨_, witness_pair_mem c γ n⟩
  refine ⟨fun b => F (Finsupp.single b 1), fun a => ?_, fun g b => ?_⟩
  · have h := hF _ _ (witness_pair_mem c γ (Finsupp.single a 1))
    rwa [eval_single_eq_coordinate, weight_single_4, one_smul, Nat.cast_one, one_mul, add_hom_eq_sum_single F] at h
  · have h1 := hF _ _ (single_sub_translate_mem c γ g b)
    have h2 := hF _ _ (single_sub_translate_mem c γ g⁻¹ (g • b))
    rw [inv_smul_smul] at h2
    rw [map_sub] at h1 h2
    linarith

end Ari_102.FiniteSupportGroup
