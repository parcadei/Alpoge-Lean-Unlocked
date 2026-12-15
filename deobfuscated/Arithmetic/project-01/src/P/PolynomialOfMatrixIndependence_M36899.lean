module
public import P.CoefficientHeightAddLe_M58117
public import P.DerivationComplementOfBracket_M90291

@[expose] public section

noncomputable section
namespace w_arith.V.number_field_polynomial_2
open w_arith.V.weighted_order_bound w_arith.V.number_field_polynomial_2.finite_span_reduction w_arith.V.number_field_polynomial_2.PolynomialSubstitution_25 Submodule
open Fintype (card)

theorem polynomial_of_matrix_independence : finite_span_reduction := by
  intro h_subset_119 hCS hR hL 𝒢 a X L κ μ _ _ f g v
  dsimp only
  intro h_le_2285 hU hg wed_100 hinv hg1 hsurj hinj
  classical
  set W := Submodule.span 𝒢.K (Set.range v) with h_loc_14994
  have hsa : 𝒢.s ≤ a := h_le_2285.1
  have h_ne_zero_72 : a ≤ L := h_le_2285.2.1
  have hX : 2 ≤ X := h_le_2285.2.2.1
  have hX1 : 1 ≤ X := by omega
  obtain ⟨i₀, hi₀⟩ := hg1
  have harnack_imaginary_part : 1 ≤ a := by
    have := Fintype.card_pos_iff.2 ⟨i₀⟩
    have := hU.1
    omega
  have h_le_6587 : 20 ≤ submodule_dimension_bound_of_span a 2 := by
    unfold submodule_dimension_bound_of_span
    exact le_trans (by norm_num) (Nat.pow_le_pow_left (by omega : 1000 ≤ 1000 * (a + 1)) 2)
  have hlo_110 : 20 * submodule_dimension_bound_of_span a 2 ≤ submodule_dimension_bound_of_span a 4 := by
    rw [show 4 = 2 + 2 from rfl, genus_bound_add]
    exact Nat.mul_le_mul_right _ h_le_6587
  have h_le_3098 : submodule_dimension_bound_of_span a 1 ≤ submodule_dimension_bound_of_span a 2 := genus_bound_mono a (by norm_num)
  have h_le_177 : submodule_dimension_bound_of_span a 0 ≤ submodule_dimension_bound_of_span a 2 := genus_bound_mono a (by norm_num)
  have mono : ∀ {L₁ L₂ : ℕ} {x : 𝒢.K}, L₁ ≤ L₂ → 𝒢.EquivariantDomainMap X L₁ x → 𝒢.EquivariantDomainMap X L₂ x :=
    fun h hx => equivariant_domain_map_mono_1 hX1 le_rfl h hx
  have hmul : ∀ {L₁ : ℕ} {x y : 𝒢.K}, a ≤ L₁ → 𝒢.EquivariantDomainMap X L₁ x → 𝒢.EquivariantDomainMap X L₁ y →
      𝒢.EquivariantDomainMap X (L₁ + submodule_dimension_bound_of_span a 1) (x * y) := fun h => domain_mul hR hsa h hX harnack_imaginary_part
  have hsub : ∀ {L₁ : ℕ} {x y : 𝒢.K}, a ≤ L₁ → 𝒢.EquivariantDomainMap X L₁ x → 𝒢.EquivariantDomainMap X L₁ y →
      𝒢.EquivariantDomainMap X (L₁ + submodule_dimension_bound_of_span a 1) (x - y) := fun h => equivariant_domain_sub hR hsa h hX harnack_imaginary_part
  have hsum : ∀ {L₁ : ℕ} (t : κ → 𝒢.K), a ≤ L₁ → (∀ i, 𝒢.EquivariantDomainMap X L₁ (t i)) →
      𝒢.EquivariantDomainMap X (L₁ + submodule_dimension_bound_of_span a 1) (∑ i, t i) := fun t h ht => projective_point_of_domain_maps hR hsa h hX hU.1 t ht
  have has_deriv_at_radial_eval : ∀ (d : Derivation ℚ 𝒢.K 𝒢.K) {x : 𝒢.K}, (∀ j, 𝒢.EquivariantDomainMap X L (d (𝒢.T j))) → 𝒢.EquivariantDomainMap X L x →
      𝒢.EquivariantDomainMap X (L + submodule_dimension_bound_of_span a 2) (d x) := fun d x hd hx =>
    (hR ℚ 𝒢 a X L).2.2.2.2.2.1 x d (arithmetic_scale_of_bound_le h_le_2285 le_rfl (by omega)) hx hd
  have h_loc_12530 : ∀ i, 𝒢.EquivariantDomainMap X (L + 1) (f i)⁻¹ := fun i =>
    ((hR ℚ 𝒢 a X L).2.2.2.2.1 (f i) (arithmetic_scale_of_bound_le h_le_2285 le_rfl (by omega)) (hU.2 i).1).2
  have expand : ∀ d : Derivation ℚ 𝒢.K 𝒢.K, d = ∑ j, d (𝒢.T j) • 𝒢.D j := (hR ℚ 𝒢 a X L).2.2.1
  have h_loc_17918 : 𝒢.IndependentTriple X L 𝒢.D := independent_triple_of_integral_condition hR 𝒢 hX
  have hq : ∀ (d : Derivation ℚ 𝒢.K 𝒢.K) i, 𝒢.EquivariantDomainMap X (L + submodule_dimension_bound_of_span a 2) (d (f i)) →
      𝒢.EquivariantDomainMap X (L + 2 * submodule_dimension_bound_of_span a 2) (d (f i) / f i) := fun d i h => by
    rw [div_eq_mul_inv]
    exact mono (by omega) (hmul (by omega) h (mono (by omega) (h_loc_12530 i)))
  have h_loc_20514 : ∀ d : Derivation ℚ 𝒢.K 𝒢.K, (∀ i, 𝒢.EquivariantDomainMap X (L + submodule_dimension_bound_of_span a 2) (d (f i))) →
      𝒢.EquivariantDomainMap X (L + 4 * submodule_dimension_bound_of_span a 2) (reflected_polynomial_derivation_bound f g d) := fun d h =>
    mono (by omega) (hsum (L₁ := L + 3 * submodule_dimension_bound_of_span a 2) _ (by omega) fun i =>
      mono (by omega) (hmul (L₁ := L + 2 * submodule_dimension_bound_of_span a 2) (by omega) (mono (by omega) (hg i)) (hq d i (h i))))
  have h_loc_5852 : ∀ d d' : Derivation ℚ 𝒢.K 𝒢.K, (∀ i, 𝒢.EquivariantDomainMap X (L + submodule_dimension_bound_of_span a 2) (d (f i))) →
      (∀ i, 𝒢.EquivariantDomainMap X (L + submodule_dimension_bound_of_span a 2) (d (g i))) → (∀ i, 𝒢.EquivariantDomainMap X (L + submodule_dimension_bound_of_span a 2) (d' (f i))) →
      (∀ i, 𝒢.EquivariantDomainMap X (L + submodule_dimension_bound_of_span a 2) (d' (g i))) → 𝒢.EquivariantDomainMap X (L + 5 * submodule_dimension_bound_of_span a 2) (alternating_log_derivation_pairing f g d d') :=
    fun d d' transformed_vector_eigenvalue con_105 h_diff_50 h_le_2147 =>
    mono (by omega) (hsum (L₁ := L + 4 * submodule_dimension_bound_of_span a 2) _ (by omega) fun i =>
      mono (by omega) (hsub (L₁ := L + 3 * submodule_dimension_bound_of_span a 2) (by omega)
        (mono (by omega) (hmul (L₁ := L + 2 * submodule_dimension_bound_of_span a 2) (by omega) (mono (by omega) (h_le_2147 i)) (hq d i (transformed_vector_eigenvalue i))))
        (mono (by omega) (hmul (L₁ := L + 2 * submodule_dimension_bound_of_span a 2) (by omega) (mono (by omega) (con_105 i)) (hq d' i (h_diff_50 i))))))
  have hDf : ∀ j i, 𝒢.EquivariantDomainMap X (L + submodule_dimension_bound_of_span a 2) (𝒢.D j (f i)) := fun j i => has_deriv_at_radial_eval _ (h_loc_17918.2 j) (hU.2 i).1
  have h_loc_2606 : ∀ j i, 𝒢.EquivariantDomainMap X (L + submodule_dimension_bound_of_span a 2) (𝒢.D j (g i)) := fun j i => has_deriv_at_radial_eval _ (h_loc_17918.2 j) (hg i)
  have hvf : ∀ b i, 𝒢.EquivariantDomainMap X (L + submodule_dimension_bound_of_span a 2) (v b (f i)) := fun b i => has_deriv_at_radial_eval _ (wed_100.2 b) (hU.2 i).1
  have h_loc_4404 : ∀ b i, 𝒢.EquivariantDomainMap X (L + submodule_dimension_bound_of_span a 2) (v b (g i)) := fun b i => has_deriv_at_radial_eval _ (wed_100.2 b) (hg i)
  obtain ⟨nu, u, h_arg_11362, h_arg_13994⟩ := ((hL ℚ 𝒢 a X L (arithmetic_scale_of_bound_le h_le_2285 le_rfl (by omega))).2.2 μ v wed_100).2.2 Empty
    (fun m => m.elim) (fun m => m.elim) (fun m => m.elim)
  set V := Sum.elim v u with h_arg_13208
  have h_mem_2477 : ∀ j, 𝒢.D j ∈ Submodule.span 𝒢.K (Set.range V) := fun j => (h_arg_13994 (𝒢.D j)).2 fun m => m.elim
  choose cf hcf using fun j => (Submodule.mem_span_range_iff_exists_fun 𝒢.K).1 (h_mem_2477 j)
  have h_loc_19169 : ∀ j x, 𝒢.EquivariantDomainMap X (L + 2 * submodule_dimension_bound_of_span a 2) (cf j x) := fun j x => by
    have h := ((hL ℚ 𝒢 a X (L + submodule_dimension_bound_of_span a 2) (arithmetic_scale_of_bound_le h_le_2285 (by omega) (by omega))).2.2 _ V h_arg_11362).2.1 (cf j)
      (fun i => by rw [hcf j]; exact mono (by omega) (h_loc_17918.2 j i)) x
    exact mono (by omega) h
  obtain ⟨compact_domain_coordinate_bound, hBD⟩ : ∃ compact_domain_coordinate_bound : Fin 𝒢.s → μ → 𝒢.K, ∀ j b, compact_domain_coordinate_bound j b = alternating_log_derivation_pairing f g (𝒢.D j) (v b) :=
    ⟨_, fun _ _ => rfl⟩
  obtain ⟨h_loc_16890, h_arg_8991⟩ : ∃ h_loc_16890 : Fin nu → Fin 𝒢.s → 𝒢.K, ∀ k j, h_loc_16890 k j = cf j (.inr k) := ⟨_, fun _ _ => rfl⟩
  obtain ⟨h_loc_5973, h_arg_14730⟩ : ∃ h_loc_5973 : Fin 𝒢.s → 𝒢.K, ∀ j, h_loc_5973 j = reflected_polynomial_derivation_bound f g (𝒢.D j) := ⟨_, fun _ => rfl⟩
  obtain ⟨h_arg_14376, h_arg_14425⟩ : ∃ h_arg_14376 : μ × μ → Fin 𝒢.s → 𝒢.K, ∀ p j,
      h_arg_14376 p j = compact_domain_coordinate_bound j p.1 * reflected_polynomial_derivation_bound f g (v p.2) - compact_domain_coordinate_bound j p.2 * reflected_polynomial_derivation_bound f g (v p.1) := ⟨_, fun _ _ => rfl⟩
  have h_le_4083 : ∀ k j, 𝒢.EquivariantDomainMap X (L + 7 * submodule_dimension_bound_of_span a 2) (h_loc_16890 k j) := fun k j => by
    rw [h_arg_8991]; exact mono (by omega) (h_loc_19169 j _)
  have h_loc_11225 : ∀ j, 𝒢.EquivariantDomainMap X (L + 7 * submodule_dimension_bound_of_span a 2) (h_loc_5973 j) := fun j => by
    rw [h_arg_14730]; exact mono (by omega) (h_loc_20514 _ (hDf j))
  have h_le_3989 : ∀ p j, 𝒢.EquivariantDomainMap X (L + 7 * submodule_dimension_bound_of_span a 2) (h_arg_14376 p j) := fun p j => by
    have hB : ∀ b, 𝒢.EquivariantDomainMap X (L + 5 * submodule_dimension_bound_of_span a 2) (compact_domain_coordinate_bound j b) := fun b => by
      rw [hBD]; exact h_loc_5852 _ _ (hDf j) (h_loc_2606 j) (hvf b) (h_loc_4404 b)
    rw [h_arg_14425]
    exact mono (by omega) (hsub (L₁ := L + 6 * submodule_dimension_bound_of_span a 2) (by omega)
      (mono (by omega) (hmul (L₁ := L + 5 * submodule_dimension_bound_of_span a 2) (by omega) (hB _) (mono (by omega) (h_loc_20514 _ (hvf p.2)))))
      (mono (by omega) (hmul (L₁ := L + 5 * submodule_dimension_bound_of_span a 2) (by omega) (hB _) (mono (by omega) (h_loc_20514 _ (hvf p.1))))))
  have h_loc_8909 : ∀ d : Derivation ℚ 𝒢.K 𝒢.K, d = ∑ x, (∑ j, cf j x * d (𝒢.T j)) • V x := fun d => by
    conv_lhs => rw [expand d]
    simp_rw [← hcf, Finset.smul_sum, smul_smul, Finset.sum_smul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun j _ => by rw [mul_comm]
  have h_mem_1344 : ∀ d : Derivation ℚ 𝒢.K 𝒢.K, d ∈ W ↔ ∀ k, ∑ j, h_loc_16890 k j * d (𝒢.T j) = 0 := by
    intro d
    simp only [h_arg_8991]
    constructor
    · intro hW k
      obtain ⟨e, he⟩ := (Submodule.mem_span_range_iff_exists_fun 𝒢.K).1 hW
      have h0 : ∑ x, ((∑ j, cf j x * d (𝒢.T j)) - Sum.elim e 0 x) • V x = 0 := by
        simp_rw [sub_smul]
        rw [Finset.sum_sub_distrib, ← h_loc_8909 d, Fintype.sum_sum_type]
        simp [h_arg_13208, he]
      have := Fintype.linearIndependent_iff.1 h_arg_11362.1 _ h0 (.inr k)
      simpa [sub_eq_zero] using this
    · intro h
      rw [h_loc_8909 d, Fintype.sum_sum_type]
      refine Submodule.add_mem _ (Submodule.sum_mem _ fun b _ =>
        Submodule.smul_mem _ _ (Submodule.subset_span ⟨b, rfl⟩)) ?_
      simp [h]
  have h_loc_19921 : ∀ d : Derivation ℚ 𝒢.K 𝒢.K, reflected_polynomial_derivation_bound f g d = ∑ j, h_loc_5973 j * d (𝒢.T j) := by
    intro d
    conv_lhs => rw [expand d]
    rw [← derivation_pairing_eq_1, map_sum]
    simp only [map_smul, derivation_pairing_eq_1, smul_eq_mul]
    exact Finset.sum_congr rfl fun j _ => by rw [h_arg_14730, mul_comm]
  have h_loc_3373 : ∀ (d : Derivation ℚ 𝒢.K 𝒢.K) b, derivation_bilinear_pairing f g d (v b) = ∑ j, compact_domain_coordinate_bound j b * d (𝒢.T j) := by
    intro d b
    conv_lhs => rw [expand d]
    rw [map_sum, LinearMap.sum_apply]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_smul, LinearMap.smul_apply, smul_eq_mul, derivation_pairing_eq, hBD, mul_comm]
  have h_loc_15784 : ∀ e : μ → 𝒢.K, reflected_polynomial_derivation_bound f g (∑ b, e b • v b) = ∑ b, e b * reflected_polynomial_derivation_bound f g (v b) := fun e => by
    rw [← derivation_pairing_eq_1, map_sum]
    simp only [map_smul, derivation_pairing_eq_1, smul_eq_mul]
  obtain ⟨w₀, h_arg_265, hw₀⟩ := hsurj (Pi.single i₀ 1)
  have h_loc_23886 : reflected_polynomial_derivation_bound f g w₀ = 1 := by
    simp only [reflected_polynomial_derivation_bound, hw₀]
    simp [Pi.single_apply, hi₀]
  obtain ⟨a₀, ha₀⟩ : ∃ b, reflected_polynomial_derivation_bound f g (v b) ≠ 0 := by
    by_contra hcon
    push Not at hcon
    obtain ⟨e, he⟩ := (Submodule.mem_span_range_iff_exists_fun 𝒢.K).1 h_arg_265
    rw [← he, h_loc_15784] at h_loc_23886
    simp [hcon] at h_loc_23886
  have ha₀' : derivation_functional f g (v a₀) ≠ 0 := by rwa [derivation_pairing_eq_1]
  obtain ⟨H, hH⟩ : ∃ H, H = W ⊓ LinearMap.ker (derivation_functional f g) := ⟨_, rfl⟩
  have h_loc_22190 : H = span 𝒢.K (Set.range v) ⊓ LinearMap.ker (derivation_functional f g) := hH
  have h_mem_283 : ∀ d ∈ H, reflected_polynomial_derivation_bound f g d = 0 := fun d hd => by
    rw [hH] at hd
    simpa using LinearMap.mem_ker.1 (Submodule.mem_inf.1 hd).2
  have h_iff_45 : ∀ d, d ∈ H ↔ (∀ k, ∑ j, h_loc_16890 k j * d (𝒢.T j) = 0) ∧ ∑ j, h_loc_5973 j * d (𝒢.T j) = 0 := fun d => by
    rw [hH, Submodule.mem_inf, LinearMap.mem_ker, derivation_pairing_eq_1, h_mem_1344, h_loc_19921]
  have h_loc_4585 : ∀ d b b', ∑ j, h_arg_14376 (b, b') j * d (𝒢.T j) =
      derivation_bilinear_pairing f g d (v b) * reflected_polynomial_derivation_bound f g (v b') - derivation_bilinear_pairing f g d (v b') * reflected_polynomial_derivation_bound f g (v b) := by
    intro d b b'
    rw [h_loc_3373 d b, h_loc_3373 d b', Finset.sum_mul, Finset.sum_mul, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun j _ => by rw [h_arg_14425]; ring
  have field_algebra_condition_4 : ∀ d, (d ∈ H ∧ ∀ x ∈ H, derivation_bilinear_pairing f g d x = 0) ↔
      ((∀ k, ∑ j, h_loc_16890 k j * d (𝒢.T j) = 0) ∧ ∑ j, h_loc_5973 j * d (𝒢.T j) = 0) ∧
        ∀ p, ∑ j, h_arg_14376 p j * d (𝒢.T j) = 0 := by
    intro d
    have hk := vanishes_on_ker_iff_minors (derivation_bilinear_pairing f g) (derivation_functional f g) v ha₀' d
    rw [← h_loc_22190] at hk
    simp only [derivation_pairing_eq_1] at hk
    constructor
    · rintro ⟨hd, h⟩
      exact ⟨(h_iff_45 d).1 hd, fun p => by rw [h_loc_4585]; exact hk.1 h p.1 p.2⟩
    · rintro ⟨hd, h⟩
      exact ⟨(h_iff_45 d).2 hd, hk.2 fun b b' => by rw [← h_loc_4585]; exact h (b, b')⟩
  obtain ⟨nR, signed_trivariate_family, h_arg_10809, h_loc_13793⟩ := ((hL ℚ 𝒢 a X (L + 7 * submodule_dimension_bound_of_span a 2)
    (arithmetic_scale_of_bound_le h_le_2285 (by omega) (by omega))).2.2 (Fin 0) (fun x => x.elim0)
    ⟨linearIndependent_empty_type, fun x => x.elim0⟩).2.2 ((Fin nu ⊕ Unit) ⊕ (μ × μ))
    (Sum.elim (Sum.elim h_loc_16890 fun _ => h_loc_5973) h_arg_14376)
    (by rintro ((k | _) | p) i; exacts [h_le_4083 k i, h_loc_11225 i, h_le_3989 p i]) (fun _ x => x.elim0)
  have h_subset_90 : ∀ d, d ∈ span 𝒢.K (Set.range signed_trivariate_family) ↔ d ∈ H ∧ ∀ x ∈ H, derivation_bilinear_pairing f g d x = 0 := by
    have hr : Set.range (Sum.elim (fun x : Fin 0 => x.elim0) signed_trivariate_family) = Set.range signed_trivariate_family := by
      rw [Set.Sum.elim_range]
      simp
    intro d
    rw [← hr, h_loc_13793, field_algebra_condition_4]
    constructor
    · intro h
      exact ⟨⟨fun k => h (.inl (.inl k)), h (.inl (.inr ()))⟩, fun p => h (.inr p)⟩
    · rintro ⟨⟨h1, h2⟩, h3⟩ ((k | _) | p)
      exacts [h1 k, h2, h3 p]
  have h_mem_55 : 𝒢.IndependentTriple X (L + 8 * submodule_dimension_bound_of_span a 2) signed_trivariate_family := by
    have := weighted_valuation_extension_compatibility h_arg_10809 Sum.inr Sum.inr_injective
    exact ⟨this.1, fun x i => mono (by omega) (this.2 x i)⟩
  have h_mem_1350 : ∀ x, signed_trivariate_family x ∈ H := fun x => ((h_subset_90 _).1 (subset_span ⟨x, rfl⟩)).1
  obtain ⟨quadratic_terms_le_exp_bound, w, h_arg_5082, h_loc_21825⟩ := ((hL ℚ 𝒢 a X (L + 8 * submodule_dimension_bound_of_span a 2)
    (arithmetic_scale_of_bound_le h_le_2285 (by omega) (by omega))).2.2 _ signed_trivariate_family h_mem_55).2.2 (Fin nu ⊕ Unit) (Sum.elim h_loc_16890 fun _ => h_loc_5973)
    (by rintro (k | _) i; exacts [mono (by omega) (h_le_4083 k i), mono (by omega) (h_loc_11225 i)])
    (by
      intro m x
      have := (h_iff_45 (signed_trivariate_family x)).1 (h_mem_1350 x)
      rcases m with k | _
      exacts [this.1 k, this.2])
  have h_loc_18966 : span 𝒢.K (Set.range (Sum.elim signed_trivariate_family w)) = H := by
    ext d
    rw [h_loc_21825, h_iff_45]
    constructor
    · intro hm
      exact ⟨fun k => hm (.inl k), hm (.inr ())⟩
    · rintro ⟨h1, h2⟩ (k | _)
      exacts [h1 k, h2]
  have h_mem_1869 : ∀ x, Sum.elim signed_trivariate_family w x ∈ H := fun x => h_loc_18966 ▸ subset_span ⟨x, rfl⟩
  have exists_det_difference_representation : ∀ x, derivation_functional f g (Sum.elim signed_trivariate_family w x) = 0 := fun x => by
    rw [derivation_pairing_eq_1]; exact h_mem_283 _ (h_mem_1869 x)
  have h_loc_3763 := linear_independent_extend_of_ker (derivation_functional f g) (Sum.elim (Sum.elim signed_trivariate_family w) fun _ : Unit => v a₀)
    h_arg_5082.1 exists_det_difference_representation ha₀'
  have h_loc_21399 := span_eq_of_span_ker (derivation_functional f g) W (Sum.elim (Sum.elim signed_trivariate_family w) fun _ : Unit => v a₀)
    (h_loc_18966.trans hH) (subset_span ⟨a₀, rfl⟩ : v a₀ ∈ span 𝒢.K (Set.range v)) ha₀'
  obtain ⟨r₀, c₀, b₀, hr₀, hc₀, h_arg_6467, h_arg_1781, h_arg_5584, h_arg_10740, h_arg_6445, h_arg_13550, h_arg_4261⟩ :=
    hCS 𝒢.K κ W f g hinv ⟨i₀, hi₀⟩ hsurj hinj
  have h_loc_107 : span 𝒢.K (Set.range (b₀ ∘ Sum.inl)) = H := by
    rw [span_inl_eq_inf_ker (derivation_functional f g) b₀ (fun x => by rw [derivation_pairing_eq_1]; exact h_arg_10740 x)
      (by rwa [derivation_pairing_eq_1]), h_arg_1781, hH]
  have h_mem_2199 : ∀ x y, x ∈ H → y ∈ H → reflected_polynomial_derivation_bound f g ⁅x, y⁆ = derivation_bilinear_pairing f g x y := fun x y hx hy => by
    rw [derivation_pairing_eq]
    exact h_subset_119 𝒢.K κ f g x y (h_mem_283 x hx) (h_mem_283 y hy)
  have h_mem_1076 : ∀ y, b₀ (.inl y) ∈ H := fun y => h_loc_107 ▸ subset_span ⟨y, rfl⟩
  have h_loc_21624 : ∀ x y, derivation_bilinear_pairing f g (b₀ (.inl (.inl x))) (b₀ (.inl y)) = 0 := fun x y =>
    (h_mem_2199 _ _ (h_mem_1076 _) (h_mem_1076 _)).symm.trans (h_arg_13550 x y)
  have h_le_7156 : (Matrix.of fun c c' => derivation_bilinear_pairing f g (b₀ (.inl (.inr c))) (b₀ (.inl (.inr c')))).det ≠ 0 := by
    convert h_arg_4261 using 2
    ext c c'
    exact (h_mem_2199 _ _ (h_mem_1076 _) (h_mem_1076 _)).symm
  have h_loc_21557 : span 𝒢.K (Set.range signed_trivariate_family) = span 𝒢.K (Set.range ((b₀ ∘ Sum.inl) ∘ Sum.inl)) := by
    ext d
    rw [mem_span_of_gram_det_ne_zero (derivation_bilinear_pairing f g) (b₀ ∘ Sum.inl) h_loc_21624 h_le_7156 d, h_loc_107, h_subset_90]
  have h_linIndep_27 : LinearIndependent 𝒢.K (b₀ ∘ Sum.inl) := h_arg_6467.comp _ Sum.inl_injective
  have h_linIndep_19 : LinearIndependent 𝒢.K ((b₀ ∘ Sum.inl) ∘ Sum.inl) := h_linIndep_27.comp _ Sum.inl_injective
  have hnR : nR = r₀ := by
    have h1 := finrank_span_eq_card h_mem_55.1
    rw [h_loc_21557, finrank_span_eq_card h_linIndep_19] at h1
    simpa using h1.symm
  have twice_const_le : nR + quadratic_terms_le_exp_bound = r₀ + c₀ := by
    have h1 := finrank_span_eq_card h_arg_5082.1
    rw [h_loc_18966, ← h_loc_107, finrank_span_eq_card h_linIndep_27] at h1
    simpa using h1.symm
  refine ⟨nR, quadratic_terms_le_exp_bound, Sum.elim (Sum.elim signed_trivariate_family w) fun _ => v a₀, ⟨h_loc_3763, ?_⟩, h_loc_21399,
    ⟨⟨by omega, by omega⟩, ?_, ?_, ?_, ha₀, ?_, ?_⟩⟩
  · rintro ((x | x) | _) i
    · exact mono (by omega) (h_arg_5082.2 (.inl x) i)
    · exact mono (by omega) (h_arg_5082.2 (.inr x) i)
    · exact mono (by omega) (wed_100.2 a₀ i)
  · rw [h_loc_21399]
    exact hinv
  · show derivation_subspace_condition (span 𝒢.K (Set.range signed_trivariate_family))
    rw [h_loc_21557]
    exact h_arg_5584
  · intro x
    exact h_mem_283 _ (h_mem_1869 x)
  · intro x y
    show reflected_polynomial_derivation_bound f g ⁅signed_trivariate_family x, Sum.elim signed_trivariate_family w y⁆ = 0
    rw [h_mem_2199 _ _ (h_mem_1350 x) (h_mem_1869 y)]
    exact ((h_subset_90 _).1 (subset_span ⟨x, rfl⟩)).2 _ (h_mem_1869 y)
  · have key := derivation_complement_of_bracket (derivation_bilinear_pairing f g) (Sum.elim signed_trivariate_family w) h_arg_5082.1
      (fun d => by rw [Sum.elim_comp_inl, h_loc_18966, h_subset_90]) fun x _ y _ => derivation_pairing_skew f g x y
    convert key using 2
    ext c c'
    exact h_mem_2199 _ _ (h_mem_1869 (.inr c)) (h_mem_1869 (.inr c'))

end w_arith.V.number_field_polynomial_2
