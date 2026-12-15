module
public import P.UniformBoxBounds_M87300

@[expose] public section

noncomputable section
namespace w_arith.V.weighted_order_bound.directional_derivative_nonneg_criterion
open NumberField Module AbcStatement_1 Filter MvPolynomial

private theorem coo_100 {K ι : Type} [Field K] [CharZero K] [Fintype ι] [DecidableEq ι]
    {d : ι → Derivation ℚ K K} {u : ι → K} (h : der_108 d u ≠ 0) (k : ι) : u k ≠ 0 := by
  intro hk
  apply h
  exact Matrix.det_eq_zero_of_column_eq_zero k fun a => by simp [hk]

private theorem map_compatible_derivation_expression {K₀ K ι : Type} [Field K₀] [CharZero K₀] [Field K] [CharZero K] [Fintype ι]
    [DecidableEq ι] (j : K₀ →+* K) (d₀ : ι → Derivation ℚ K₀ K₀) (d : ι → Derivation ℚ K K)
    (h : ∀ a x, j (d₀ a x) = d a (j x)) (u : ι → K₀) : j (der_108 d₀ u) = der_108 d (j ∘ u) := by
  unfold der_108
  rw [RingHom.map_det]
  congr 1
  ext a k
  simp [RingHom.mapMatrix_apply, map_div₀, h]

theorem intermediate_field_polynomial_condition_102 : number_field_uniformity_3 := by
  intro value points relation constants weighted_order_integrality frames finite_type_field_condition gate 𝒮 X B _ ξ hξ ε hε
  have h_loc_16021 : ∀ᶠ i in 𝒮.U, 0 ≤ 𝒮.J i := 𝒮.tendsto.eventually_ge_atTop 0
  rcases Nat.eq_zero_or_pos X.s with hs | hs
  · have : IsEmpty (Fin X.s) := by rw [hs]; infer_instance
    filter_upwards [𝒮.𝔸.val_one, h_loc_16021] with i h1 blo_104 b
    have h_loc_2086 : ∀ β, der_108 X.D (ξ β) = 1 := fun β => Matrix.det_isEmpty
    calc _ = ∑ᶠ _ : Option Nat.Primes, (0 : ℝ) := finsum_congr fun w => by
            cases w <;> simp [h_loc_2086, h1, rational_place_norm]
      _ = 0 := finsum_zero
      _ ≤ ε * 𝒮.J i := mul_nonneg hε.le blo_104
  classical
  have eva_108 : ∀ β k, ξ β k ≠ 0 := fun β k => coo_100 (hξ β) k
  obtain ⟨K₀, h_arg_2945, h_arg_8467, j, infinite_place_bounds_1, T₀, y₀, h_loc_11831, hfg, hbasis, hT, hy, hκ⟩ :=
    constants X.K X.κ X.s X.T (B × Fin X.s) (fun p => ξ p.1 p.2) X.basis
  obtain ⟨h_loc_13854, h_loc_10244⟩ : ∃ h_loc_13854 : B → Fin X.s → K₀, ∀ β k, j (h_loc_13854 β k) = ξ β k :=
    ⟨fun β k => y₀ (β, k), fun β k => congrFun hy (β, k)⟩
  obtain ⟨D₀, h_arg_11691, h_arg_1819⟩ := finite_type_field_condition K₀ infinite_place_bounds_1 X.s T₀ hbasis
  have hres : ∀ a x, j (D₀ a x) = X.D a (j x) :=
    weighted_order_integrality K₀ X.K j infinite_place_bounds_1 X.κ X.s T₀ D₀ X.D hbasis hκ ⟨h_arg_11691, h_arg_1819⟩ (by rw [hT]; exact ⟨X.vertical, X.dual⟩)
  have h_loc_2086 : ∀ β, j (der_108 D₀ (h_loc_13854 β)) = der_108 X.D (ξ β) := fun β => by
    rw [map_compatible_derivation_expression j D₀ X.D hres]
    congr 1
    funext k
    exact h_loc_10244 β k
  have h_loc_7967 : ∀ β k, h_loc_13854 β k ≠ 0 := fun β k h => eva_108 β k (by rw [← h_loc_10244 β k, h, map_zero])
  have h_ne_zero_1010 : ∀ β, der_108 D₀ (h_loc_13854 β) ≠ 0 := fun β h => hξ β (by rw [← h_loc_2086 β, h, map_zero])
  let X₀ : FieldWithFinitelyGeneratedSubfield :=
    { K := K₀, κ := infinite_place_bounds_1, local_field_condition_5 := h_loc_11831, fg := hfg, s := X.s, T := T₀, basis := hbasis, D := D₀,
      vertical := h_arg_11691, dual := h_arg_1819 }
  obtain ⟨S, G, h_arg_2137, h_loc_22808, hle_120, hgate⟩ := gate X₀ hs B h_loc_13854 h_loc_7967 h_ne_zero_1010
  choose ConjugatePeriodLattice h_mem_990 using fun g : K₀ => 𝒮.𝔸.bounded (X.ι (j g))
  obtain ⟨e, he⟩ := hgate ε hε (∑ g ∈ G, |ConjugatePeriodLattice g|)
  obtain ⟨c, hc, hrel⟩ := relation 𝒮.U 𝒮.J (fun _ => ℚ) 𝒮.𝔸 X.K X.ι X.κ X.s X.T 𝒮.tendsto
    (fun y hy => by obtain ⟨x, rfl⟩ := X.exists_theta_mem_mul_with_smul_identity y hy; exact ⟨x, (X.mem_iff x).2 hy, rfl⟩) X.basis.1 e
  obtain ⟨ρ, hρ, hgate'⟩ := he 1 (Set.mem_singleton 1) c hc
  let G' : Finset K₀ := G ∪ Finset.univ.image (fun p : B × Fin X.s => h_loc_13854 p.1 p.2) ∪
    Finset.univ.image (fun β => der_108 D₀ (h_loc_13854 β))
  have matrix_entry_mem : ∀ g ∈ G, g ∈ G' := fun g hg => Finset.mem_union_left _ (Finset.mem_union_left _ hg)
  have h_mem_2086 : ∀ β k, h_loc_13854 β k ∈ G' := fun β k =>
    Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ (β, k))))
  have mem_power_series_ideal_pow_iff : ∀ β, der_108 D₀ (h_loc_13854 β) ∈ G' := fun β =>
    Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ β))
  have h_loc_7538 : ∀ᶠ i in 𝒮.U, 1 ≤ ρ * 𝒮.J i := by
    filter_upwards [𝒮.tendsto.eventually_ge_atTop ρ⁻¹] with i hi
    calc (1 : ℝ) = ρ * ρ⁻¹ := (mul_inv_cancel₀ hρ.ne').symm
      _ ≤ ρ * 𝒮.J i := mul_le_mul_of_nonneg_left hi hρ.le
  have h_le_5958 : ∀ᶠ i in 𝒮.U, ∀ y ∈ S, ht (𝒮.𝔸.val i (X.ι (j y))) ≤ ρ * 𝒮.J i :=
    (eventually_all_finset S).2 fun y hy => (X.mem_iff _).1 (hκ y (h_arg_2137 y hy)) ρ hρ
  have h_loc_20355 : ∀ᶠ i in 𝒮.U, ∀ g ∈ G, ht (𝒮.𝔸.val i (X.ι (j g))) ≤ ConjugatePeriodLattice g * 𝒮.J i :=
    (eventually_all_finset G).2 fun g _ => h_mem_990 g
  have h_ne_zero_1042 : ∀ᶠ i in 𝒮.U, ∀ β k, 𝒮.𝔸.val i (X.ι (ξ β k)) ≠ 0 :=
    eventually_all.2 fun β => eventually_all.2 fun k =>
      (value 𝒮.U 𝒮.J (fun _ => ℚ) 𝒮.𝔸).2.2.2.1 _ ((map_ne_zero X.ι).2 (eva_108 β k))
  filter_upwards [points 𝒮.U 𝒮.J (fun _ => ℚ) 𝒮.𝔸 K₀ (X.ι.comp j) G', h_loc_16021, h_loc_7538, h_le_5958, h_loc_20355, h_ne_zero_1042, hrel]
    with i h_loc_8439 blo_104 h_arg_3563 h_le_6181 h_ne_zero_631 hui h_loc_19415 b
  obtain ⟨z, hz⟩ := h_loc_8439
  by_contra hlt
  rw [not_le] at hlt
  obtain ⟨a, b', pairing_sub_left⟩ := frames B (Fin X.s) (fun β => 𝒮.𝔸.val i (X.ι (der_108 X.D (ξ β))))
    (fun β k => 𝒮.𝔸.val i (X.ι (ξ β k))) hui b
  have hfz : ε * ((1 : ℕ) : ℝ) * 𝒮.J i ≤
      adelic_height (fun β => z.val (der_108 D₀ (h_loc_13854 β))) (fun β k => z.val (h_loc_13854 β k)) a b' := by
    have e1 : (fun β => z.val (der_108 D₀ (h_loc_13854 β))) = fun β => 𝒮.𝔸.val i (X.ι (der_108 X.D (ξ β))) :=
      funext fun β => by rw [(hz _ (mem_power_series_ideal_pow_iff β)).2, RingHom.comp_apply, h_loc_2086]
    have e2 : (fun β k => z.val (h_loc_13854 β k)) = fun β k => 𝒮.𝔸.val i (X.ι (ξ β k)) :=
      funext fun β => funext fun k => by rw [(hz _ (h_mem_2086 β k)).2, RingHom.comp_apply, h_loc_10244]
    rw [e1, e2, pairing_sub_left, Nat.cast_one, mul_one]
    convert hlt.le
  have hdisc : 1 + Real.log |((discr ℚ : ℤ) : ℝ)| ≤ ρ * 𝒮.J i := by
    rw [NumberField.discr_rat]
    simpa using h_arg_3563
  have h_loc_18029 : ∀ y ∈ S, ht (z.val y) ≤ ρ * 𝒮.J i := fun y hy => by
    rw [(hz y (matrix_entry_mem y (h_loc_22808 hy))).2]
    exact h_le_6181 y hy
  have h_loc_3456 : ∀ g ∈ G, ht (z.val g) ≤ (∑ g ∈ G, |ConjugatePeriodLattice g|) * 𝒮.J i := fun g hg => by
    rw [(hz g (matrix_entry_mem g hg)).2]
    refine (h_ne_zero_631 g hg).trans (mul_le_mul_of_nonneg_right ?_ blo_104)
    exact (le_abs_self _).trans (Finset.single_le_sum (f := fun g => |ConjugatePeriodLattice g|) (fun g _ => abs_nonneg _) hg)
  obtain ⟨H, h_ne_zero_173, h_loc_10253, h_loc_1738, h_arg_2766⟩ := hgate' ℚ (Module.finrank_self ℚ) z (𝒮.J i)
    (fun g hg => (hz g (matrix_entry_mem g hg)).1) hdisc h_loc_18029 h_loc_3456 a b' hfz
  have h_loc_16434 : (fun k => z.val (T₀ k)) = fun k => 𝒮.𝔸.val i (X.ι (X.T k)) := funext fun k => by
    rw [(hz _ (matrix_entry_mem _ (hle_120 k))).2, RingHom.comp_apply, ← hT]
    rfl
  have exi_115 : eval (fun k => 𝒮.𝔸.val i (X.ι (X.T k))) H = 0 := by
    rw [← h_loc_16434]
    exact h_arg_2766
  exact h_ne_zero_173 (h_loc_19415 H h_loc_10253 h_loc_1738 exi_115)

end w_arith.V.weighted_order_bound.directional_derivative_nonneg_criterion
