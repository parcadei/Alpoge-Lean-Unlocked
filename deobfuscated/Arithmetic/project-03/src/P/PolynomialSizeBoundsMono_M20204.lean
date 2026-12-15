module
public import P.DerivationRankConditions_M67838

@[expose] public section

noncomputable section
namespace w_arith.V.number_field_polynomial_2.PolynomialSubstitution_25

theorem genus_bound_zero (a : ℕ) : submodule_dimension_bound_of_span a 0 = 1 := by simp [submodule_dimension_bound_of_span]

theorem genus_bound_of_span_succ (a k : ℕ) : submodule_dimension_bound_of_span a (k + 1) = 1000 * (a + 1) * submodule_dimension_bound_of_span a k := by
  simp only [submodule_dimension_bound_of_span, pow_succ']

theorem one_le_one_add_log_discr_1 (a k : ℕ) : 1 ≤ submodule_dimension_bound_of_span a k := Nat.one_le_pow _ _ (by omega)

theorem genus_bound_pos (a k : ℕ) : 0 < submodule_dimension_bound_of_span a k := one_le_one_add_log_discr_1 a k

theorem genus_bound_mono (a : ℕ) {k k' : ℕ} (h : k ≤ k') : submodule_dimension_bound_of_span a k ≤ submodule_dimension_bound_of_span a k' :=
  Nat.pow_le_pow_right (by omega) h

theorem genus_bound_monotone_1 {a a' : ℕ} (k : ℕ) (h : a ≤ a') : submodule_dimension_bound_of_span a k ≤ submodule_dimension_bound_of_span a' k :=
  Nat.pow_le_pow_left (by omega) k

theorem genus_bound_mono_1 {a a' k k' : ℕ} (ha : a ≤ a') (hk : k ≤ k') : submodule_dimension_bound_of_span a k ≤ submodule_dimension_bound_of_span a' k' :=
  (genus_bound_monotone_1 k ha).trans (genus_bound_mono a' hk)

theorem genus_bound_add (a j k : ℕ) : submodule_dimension_bound_of_span a (j + k) = submodule_dimension_bound_of_span a j * submodule_dimension_bound_of_span a k := pow_add _ _ _

theorem le_genus_bound_of_span (a k : ℕ) : k ≤ submodule_dimension_bound_of_span a k :=
  (Nat.lt_two_pow_self).le.trans (Nat.pow_le_pow_left (by omega) k)

theorem le_genus_bound_of_span_1 {a k : ℕ} (hk : 1 ≤ k) : a ≤ submodule_dimension_bound_of_span a k := by
  have h1 : a ≤ submodule_dimension_bound_of_span a 1 := by simp only [submodule_dimension_bound_of_span, pow_one]; omega
  exact h1.trans (genus_bound_mono a hk)

theorem genus_bound_add_le_1 (a j k : ℕ) : submodule_dimension_bound_of_span a j + submodule_dimension_bound_of_span a k ≤ submodule_dimension_bound_of_span a (max j k + 1) := by
  have hj := genus_bound_mono a (le_max_left j k)
  have hk := genus_bound_mono a (le_max_right j k)
  rw [genus_bound_of_span_succ]
  have : 2 * submodule_dimension_bound_of_span a (max j k) ≤ 1000 * (a + 1) * submodule_dimension_bound_of_span a (max j k) := Nat.mul_le_mul_right _ (by omega)
  omega

theorem polynomial_size_bounds_mono_2 {L L' : ℕ} (h : L ≤ L') : size L ≤ size L' :=
  Nat.pow_le_pow_right (by norm_num) (Nat.pow_le_pow_right (by norm_num) h)

theorem two_le_twice_floor_exp_add_one (L : ℕ) : 2 ≤ size L := by
  unfold size
  calc 2 = 2 ^ 1 := by norm_num
    _ ≤ 2 ^ 2 ^ L := Nat.pow_le_pow_right (by norm_num) (Nat.one_le_two_pow)

open MvPolynomial

section Sized
variable {X X' L L' : ℕ} {σ K : Type} [CommRing K] {y : σ → K} {f : K}

theorem sized_mono (hX : 1 ≤ X) (h_loc_12064 : X ≤ X') (hL : L ≤ L') (h : Sized_1 X L y f) : Sized_1 X' L' y f := by
  obtain ⟨P, hP, hS, he⟩ := h
  obtain ⟨hd, hn⟩ := hS
  refine ⟨P, hP, ⟨hd.trans (polynomial_size_bounds_mono_2 hL), hn.trans ?_⟩, he⟩
  exact (Nat.pow_le_pow_left h_loc_12064 _).trans (Nat.pow_le_pow_right (hX.trans h_loc_12064) (polynomial_size_bounds_mono_2 hL))

theorem sized_zero (hX : 1 ≤ X) : Sized_1 X L y (0 : K) := by
  refine ⟨MvPolynomial.X none, X_ne_zero _, ⟨?_, ?_⟩, by simp⟩
  · rw [totalDegree_X]
    exact (by norm_num : 1 ≤ 2).trans (two_le_twice_floor_exp_add_one L)
  · classical
    simp [w_arith.exists_symplectic_action_with_shift.IntegralPolynomialModel_1.coefficient_height, support_X, coeff_X]
    exact Nat.one_le_pow _ _ hX

theorem sized_one (hX : 2 ≤ X) : Sized_1 X L y (1 : K) := by
  classical
  have eva_108 : (Finsupp.single none 1 : Option σ →₀ ℕ) ≠ 0 := Finsupp.single_ne_zero.2 one_ne_zero
  refine ⟨MvPolynomial.X none - 1, ?_, ⟨?_, ?_⟩, by simp⟩
  · intro h
    have := congrArg (MvPolynomial.eval fun _ => (0 : ℤ)) h
    simp at this
  · refine (totalDegree_sub _ _).trans ?_
    rw [totalDegree_X, totalDegree_one]
    exact (by norm_num : max 1 0 ≤ 2).trans (two_le_twice_floor_exp_add_one L)
  · have hs : (MvPolynomial.X none - 1 : MvPolynomial (Option σ) ℤ).support ⊆ {Finsupp.single none 1, 0} := by
      intro m hm
      rw [mem_support_iff, coeff_sub, coeff_X, coeff_one] at hm
      simp only [Finset.mem_insert, Finset.mem_singleton]
      by_contra hc
      push Not at hc
      simp [Ne.symm hc.1, Ne.symm hc.2] at hm
    calc w_arith.exists_symplectic_action_with_shift.IntegralPolynomialModel_1.coefficient_height (MvPolynomial.X none - 1 : MvPolynomial (Option σ) ℤ)
        ≤ ∑ m ∈ {Finsupp.single none 1, 0}, ((MvPolynomial.X none - 1 : MvPolynomial (Option σ) ℤ).coeff m).natAbs :=
          Finset.sum_le_sum_of_subset hs
      _ = 2 := by
          rw [Finset.sum_pair eva_108]
          simp [coeff_X, coeff_one, eva_108, eva_108.symm]
      _ ≤ X := hX
      _ ≤ X ^ size L := Nat.le_self_pow (by have := two_le_twice_floor_exp_add_one L; omega) X
end Sized

variable {F : Type} [Field F] {𝒢 : Germ F} {X X' L L' a a' : ℕ}

theorem equivariant_map_of_integral_condition (hX : 1 ≤ X) : 𝒢.EquivariantDomainMap X L 0 := ⟨𝒢.z.A.zero_mem, sized_zero hX⟩

theorem equivariant_domain_map_of_growth (hX : 2 ≤ X) : 𝒢.EquivariantDomainMap X L 1 := ⟨𝒢.z.A.one_mem, sized_one hX⟩

theorem equivariant_domain_map_mono_1 (hX : 1 ≤ X) (h_loc_12064 : X ≤ X') (hL : L ≤ L') {f : 𝒢.K} (h : 𝒢.EquivariantDomainMap X L f) : 𝒢.EquivariantDomainMap X' L' f :=
  ⟨h.1, sized_mono hX h_loc_12064 hL h.2⟩

theorem independent_triple_mono (hX : 1 ≤ X) (h_loc_12064 : X ≤ X') (hL : L ≤ L') {κ : Type} {v : κ → Derivation ℚ 𝒢.K 𝒢.K}
    (h : 𝒢.IndependentTriple X L v) : 𝒢.IndependentTriple X' L' v :=
  ⟨h.1, fun b i => equivariant_domain_map_mono_1 hX h_loc_12064 hL (h.2 b i)⟩

theorem weighted_valuation_extension_compatibility {κ κ' : Type} {v : κ → Derivation ℚ 𝒢.K 𝒢.K} (h : 𝒢.IndependentTriple X L v) (e : κ' → κ)
    (he : Function.Injective e) : 𝒢.IndependentTriple X L (v ∘ e) :=
  ⟨h.1.comp e he, fun b i => h.2 (e b) i⟩

theorem scale_separation_bounds_mono (hX : 1 ≤ X) (ha : a ≤ a') (h_loc_12064 : X ≤ X') (hL : L ≤ L') {ι : Type} [Fintype ι] {f : ι → 𝒢.K}
    (h : 𝒢.ScaleSeparationBounds a X L f) : 𝒢.ScaleSeparationBounds a' X' L' f :=
  ⟨h.1.trans ha, fun l => ⟨equivariant_domain_map_mono_1 hX h_loc_12064 hL (h.2 l).1, (h.2 l).2⟩⟩

theorem iterate_upper_bound_mono {𝒢 : Germ ℚ} (hX : 1 ≤ X) (h_loc_12064 : X ≤ X') (hL : L ≤ L') {J : ℝ} {ι : Type} [Fintype ι]
    {f : ι → 𝒢.K} (h : 𝒢.IterateUpperBound a X L J f) : 𝒢.IterateUpperBound a X' L' J f :=
  ⟨scale_separation_bounds_mono hX le_rfl h_loc_12064 hL h.1, h.2⟩

theorem iterate_upper_bound_mono_1 {𝒢 : Germ ℚ} (ha : a ≤ a') {J : ℝ} (blo_104 : 0 ≤ J) {ι : Type} [Fintype ι]
    {f : ι → 𝒢.K} (h : 𝒢.IterateUpperBound a X L J f) : 𝒢.IterateUpperBound a' X L J f :=
  ⟨⟨h.1.1.trans ha, h.1.2⟩, h.2.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast ha) blo_104)⟩

section Laws
variable [CharZero F]

theorem derivation_constraint_of_etale (hR : absolute_value_integral_condition) (𝒢 : Germ F) (d : Derivation ℚ 𝒢.K 𝒢.K) (h : ∀ i, d (𝒢.T i) = 0) :
    d = 0 := by
  rw [(hR F 𝒢 0 0 0).2.2.1 d]
  simp [h]

theorem germ_derivation_ext (hR : absolute_value_integral_condition) (𝒢 : Germ F) {d d' : Derivation ℚ 𝒢.K 𝒢.K} (h : ∀ i, d (𝒢.T i) = d' (𝒢.T i)) :
    d = d' :=
  sub_eq_zero.1 (derivation_constraint_of_etale hR 𝒢 _ fun i => by simp [h i])

theorem germ_derivation_lie_eq_zero (hR : absolute_value_integral_condition) (𝒢 : Germ F) (i j : Fin 𝒢.s) : ⁅𝒢.D i, 𝒢.D j⁆ = 0 :=
  derivation_constraint_of_etale hR 𝒢 _ fun k => by
    rw [Derivation.commutator_apply, 𝒢.dual, 𝒢.dual]
    split_ifs <;> simp

theorem equivariant_domain_map_coordinate (hR : absolute_value_integral_condition) (𝒢 : Germ F) (hX : 2 ≤ X) (i : Fin 𝒢.s) : 𝒢.EquivariantDomainMap X L (𝒢.T i) :=
  ((hR F 𝒢 0 X L).2.1 hX).2 i

theorem independent_triple_of_integral_condition (hR : absolute_value_integral_condition) (𝒢 : Germ F) (hX : 2 ≤ X) : 𝒢.IndependentTriple X L 𝒢.D :=
  ((hR F 𝒢 0 X L).2.1 hX).1
end Laws

end w_arith.V.number_field_polynomial_2.PolynomialSubstitution_25
