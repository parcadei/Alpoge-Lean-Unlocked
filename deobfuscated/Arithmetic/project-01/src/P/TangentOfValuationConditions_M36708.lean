module
public import P.BoundedRelationOfCoordinateRatios_M75195
public import P.CountableAdjoin_M61633
public import P.ValuationCompatibleDerivationExtension_M06601
public import P.IsAlgebraicMapOfAdjoin_M64972

@[expose] public section

noncomputable section
namespace w_arith.AbelianHeights_1.RelativeForm_1
open w_arith.AbelianHeights_1.Neron_1 w_arith.AbelianHeights_1.Dual w_arith.AbelianHeights_1.intermediate_field_valuation_condition_39 NumberField Polynomial IntermediateField NumberFieldExtensions_2
open scoped NNReal ENNReal
theorem NumberFieldExtensions_2.abelian_variety_field_bound (hk : WittHomogeneityHypotheses) (h_loc_4808 : arithmetic_dedekind_polynomial_condition) (h_loc_4299 : WittPolynomialWitness_1) (uniform_number_field_tuple_estimate : ded_100)
    (h_loc_22416 : exists_compatible_character_at_point) (h_loc_22298 : dedekind_place_condition_2) (h_loc_4848 : dedekind_lattice_condition_2) (hAdd : dedekind_field_condition_5) [Algebra base_field ℂ]
    {K : Ground_1} [NumberField K] {A : AbelianVariety_1 K} {L : Ground_1} [NumberField L] {W ι : Type} [AddCommGroup W]
    [Fintype ι] {G δ n : ℕ} (𝒞 : SeparatingFormFamily A L W ι G δ n) {g : ℕ} {φ : A.coordinate_field_of_two_families} {x : Fin g → A.coordinate_field_of_two_families}
    {F : Type} [Field F] [Algebra base_field F] {ψ : A.coordinate_field_of_two_families →+* F} {s : AbsoluteValueExtensionPoint}
    (hψ : ProperFlatModel (algebraMap K base_field) ψ) (hx : Dua_100 K x) (hT : coordinate_field_element_tuple_condition A φ x) (w : Valuation ℂ ℝ≥0)
    (b : W) (χ : A.coordinate_field_of_two_families →+* ℂ) (E : Fin G → Derivation base_field ℂ ℂ) (hb : 𝒞.p b (𝒞.f none) ≠ 0)
    (hu : AlgebraicIndependent base_field (exists_embedding_transcendental_image 𝒞.p 𝒞.f b)) (hχ : point_character_compatible (𝒞.down b) χ)
    (hw : ∀ c, w (algebraMap base_field ℂ c) = s.v c)
    (hwu : ∀ y, bounded_algebraic_relation_1 (exists_embedding_transcendental_image 𝒞.p 𝒞.f b) y → ∃ c, w y = s.v c)
    (hn : ∀ i, s.v n * w (tangent_minor_cross_identity 𝒞.p 𝒞.f b i) ≤ 1)
    (hE : ∀ i j, E i (exists_embedding_transcendental_image 𝒞.p 𝒞.f b j) = if i = j then 1 else 0)
    (v : Valuation F ℝ≥0) (t : ℝ≥0) (hN : top_form_bound s v (gram_form_eq_quadratic_of_sum base_field (ψ φ) (ψ ∘ x)) t) :
    s.v n ^ (4 * g) * t ≤ Finset.univ.sup fun I : Fin g → Fin G => w (value_1 φ x χ (E ∘ I)) := by
  classical
  set u := exists_embedding_transcendental_image 𝒞.p 𝒞.f b with h_arg_6372
  obtain ⟨⟨T, ψ', hme_102, complex_function_pairing, h_arg_1622⟩, -⟩ := (hk.stable_lift_of_double_jump F s v g).2 _ t hN
  have hbase : ∀ (M : IntermediateField base_field ℂ) e, exists_valuation_adapted_coordinates L e ∈ M := fun M e => M.algebraMap_mem _
  set block_fractional_action : IntermediateField base_field ℂ := adjoin base_field (Set.range fun e : ι × ι => 𝒞.p b e.1 / 𝒞.p b e.2) with h_loc_7283
  have h_loc_16665 : Countable block_fractional_action := countable_adjoin _
  have h_mem_1955 : ∀ y ∈ block_fractional_action, bounded_algebraic_relation_1 u y := bounded_relation_of_coordinate_ratios 𝒞 hb hu
  have h_mem_100 : ∀ i j, 𝒞.p b i / 𝒞.p b j ∈ block_fractional_action := fun i j => subset_adjoin _ _ ⟨(i, j), rfl⟩
  have h_mem_1977 : ∀ i, u i ∈ block_fractional_action := fun i => h_mem_100 _ _
  have h_mem_827 : ∀ y, χ y ∈ block_fractional_action := fun y =>
    ((h_loc_22416 K A L W ι G δ n 𝒞).1 block_fractional_action.toSubfield h_loc_16665 (fun e => hbase block_fractional_action e)).1 b χ hχ (fun i j => h_mem_100 i j) y
  obtain ⟨a, w', h_loc_10277, h_arg_5051, h_loc_17202⟩ := h_loc_4848 F s v g T block_fractional_action w hme_102 h_loc_16665 hw fun y hy => hwu y (h_mem_1955 y hy)
  set h_loc_14622 : A.coordinate_field_of_two_families →+* ℂ := (a : F →+* ℂ).comp ψ with h_loc_21700
  have h_loc_14394 : h_loc_14622.comp (algebraMap K A.coordinate_field_of_two_families) = exists_valuation_adapted_coordinates K := by
    rw [h_loc_21700, RingHom.comp_assoc, hψ.1, ← RingHom.comp_assoc, AlgHom.comp_algebraMap]
  obtain ⟨has_bounded_polynomial_representation, hPa, -⟩ := (hk.finite_valuation_data K ℂ A (exists_valuation_adapted_coordinates K)).1 h_loc_14622 h_loc_14394
  set c := b - 𝒞.up has_bounded_polynomial_representation with hc
  have hdc : 𝒞.down c = 𝒞.down b - has_bounded_polynomial_representation := by rw [hc, map_sub, 𝒞.down_up]
  set Int_101 : IntermediateField base_field ℂ := adjoin base_field (Set.range fun e : ι × ι => 𝒞.p c e.1 / 𝒞.p c e.2) with hBc
  have h_loc_24156 : Countable Int_101 := countable_adjoin _
  have h_mem_1224 : ∀ i j, 𝒞.p c i / 𝒞.p c j ∈ Int_101 := fun i j => subset_adjoin _ _ ⟨(i, j), rfl⟩
  have h_loc_25187 : ∀ y, bounded_algebraic_relation_1 (a ∘ T) (h_loc_14622 y) := fun y => bounded_relation_of_tangent_family hme_102.frame.basis a (ψ y)
  obtain ⟨h_arg_3231, h_arg_10006⟩ := algebraic_independence_and_dependence_map hx h_loc_14622 h_loc_14394
  have h_loc_411 : AlgebraicIndependent base_field (Sum.elim u (a ∘ T)) := algebraic_independent_sum_elim_1 hu block_fractional_action h_mem_1977 h_loc_10277
  have h_loc_10039 : AlgebraicIndependent block_fractional_action (h_loc_14622 ∘ x) :=
    (h_loc_4299 (Fin G) (Fin g) u (a ∘ T) block_fractional_action h_loc_411).1 h_mem_1955 (Fin g) (h_loc_14622 ∘ x) h_arg_3231 fun j => h_loc_25187 (x j)
  have h_loc_351 : AlgebraicIndependent base_field (Sum.elim u (h_loc_14622 ∘ x)) := algebraic_independent_sum_elim_1 hu block_fractional_action h_mem_1977 h_loc_10039
  have log_height_rat_cast_le_1 : ∀ (t : Fin g → ℂ), (∀ y, bounded_algebraic_relation_1 t (h_loc_14622 y)) →
      ∀ i, IsAlgebraic (adjoin Int_101 (Set.range t)) (u i) := by
    intro t ht i
    have h_loc_19919 := (h_loc_22416 K A L W ι G δ n 𝒞).1 (generated_complex_subfield Int_101 t) (countable_algebraic_locus Int_101 t)
      fun e => base_mem_algebraic_closure t (hbase Int_101 e)
    have height_linear_forms_le : is_adapted_family 𝒞.p (generated_complex_subfield Int_101 t) (𝒞.up has_bounded_polynomial_representation) :=
      h_loc_19919.2.1 has_bounded_polynomial_representation h_loc_14622 hPa fun y => mem_algebraic_locus_of_relation Int_101 (ht y)
    have hcM : is_adapted_family 𝒞.p (generated_complex_subfield Int_101 t) c := fun i j => base_mem_algebraic_closure t (h_mem_1224 i j)
    have h_le_6898 : is_adapted_family 𝒞.p (generated_complex_subfield Int_101 t) b := by
      have h := h_loc_19919.2.2 _ _ height_linear_forms_le (h_loc_19919.2.2 _ _ (h_loc_19919.2.2 _ _ hcM hcM) hcM)
      rwa [show 𝒞.up has_bounded_polynomial_representation - ((c - c) - c) = b by rw [hc]; abel] at h
    exact mem_algebraic_closure_iff_1.1 (h_le_6898 _ _)
  have hdim : ∀ z : Option (Fin G) → Int_101, ¬AlgebraicIndependent base_field z := h_loc_22298 W ι 𝒞.p G c 𝒞.dependent
  have h_loc_2645 : AlgebraicIndependent Int_101 (a ∘ T) := (h_loc_4299 (Fin G) (Fin g) u (a ∘ T) Int_101 h_loc_411).2 hdim (log_height_rat_cast_le_1 _ h_loc_25187)
  have h_loc_22382 : AlgebraicIndependent Int_101 (h_loc_14622 ∘ x) :=
    (h_loc_4299 (Fin G) (Fin g) u (h_loc_14622 ∘ x) Int_101 h_loc_351).2 hdim (log_height_rat_cast_le_1 _ h_arg_10006)
  have hD : ∀ k : Fin g, ∃ D : Derivation base_field ℂ ℂ, (∀ y ∈ Int_101, D y = 0) ∧
      ∀ j, D ((a ∘ T) j) = if k = j then 1 else 0 := fun k => (h_loc_4808 (Fin g) (a ∘ T)).1 Int_101 _ h_loc_2645
  choose D h_loc_1476 h_loc_10976 using hD
  obtain ⟨h_monic_7, h_monic_49, h_arg_9284⟩ := hT.1 has_bounded_polynomial_representation h_loc_14622 hPa
  have h_loc_9276 : h_monic_7.comp (algebraMap K A.coordinate_field_of_two_families) = exists_valuation_adapted_coordinates K := ((hk.finite_valuation_data K ℂ A (exists_valuation_adapted_coordinates K)).2.1 _ _ h_monic_49).1
  have h_loc_1384 : ∀ y, bounded_algebraic_relation_1 (a ∘ T) (h_monic_7 y) := fun y => mem_algebraic_locus_iff.1 <|
    (adjoin_le_iff.2 (by rintro _ ⟨z, rfl⟩; exact mem_algebraic_locus_iff.2 (h_loc_25187 z))) (h_arg_9284 y)
  have h_loc_24458 : AlgebraicIndependent block_fractional_action (h_monic_7 ∘ x) := (h_loc_4299 (Fin G) (Fin g) u (a ∘ T) block_fractional_action h_loc_411).1 h_mem_1955 (Fin g) (h_monic_7 ∘ x)
    (algebraic_independence_and_dependence_map hx h_monic_7 h_loc_9276).1 fun j => h_loc_1384 (x j)
  obtain ⟨h_loc_17181, h_loc_18873, -, -⟩ := hT.2 (-has_bounded_polynomial_representation) (𝒞.down b) h_monic_7 χ block_fractional_action h_monic_49 hχ h_mem_827 h_loc_24458
  have h_loc_21695 : point_character_compatible (𝒞.down c) h_loc_17181 := by rw [hdc, sub_eq_neg_add]; exact h_loc_18873
  have h_mem_198 : ∀ y, h_loc_17181 y ∈ Int_101 := fun y =>
    ((h_loc_22416 K A L W ι G δ n 𝒞).1 Int_101.toSubfield h_loc_24156 (fun e => hbase Int_101 e)).1 c h_loc_17181 h_loc_21695 (fun i j => h_mem_1224 i j) y
  obtain ⟨ζ, hζ, -, h_loc_18781⟩ := hT.2 has_bounded_polynomial_representation (𝒞.down c) h_loc_14622 h_loc_17181 Int_101 hPa h_loc_21695 h_mem_198 h_loc_22382
  have h_loc_2443 : ζ = χ := by
    rw [show has_bounded_polynomial_representation + 𝒞.down c = 𝒞.down b by rw [hdc]; abel] at hζ
    exact ((hk.finite_valuation_data K ℂ A (exists_valuation_adapted_coordinates K)).2.1 _ _ hχ).2 ζ hζ
  have h_loc_25190 := h_loc_18781 D fun k y => h_loc_1476 k _ (h_mem_198 y)
  rw [h_loc_2443] at h_loc_25190
  have h_loc_14555 := ((uniform_number_field_tuple_estimate base_field F g (ψ φ) (ψ ∘ x) (a : F →+* ℂ) D w' 1).1 fun k e => by simp).1 ψ' T complex_function_pairing
  have dif_105 : value_1 ψ' T (a : F →+* ℂ) D = a ψ' := by
    have h1 : (Matrix.of fun k j => D k (a (T j))) = 1 := by
      ext k j
      simpa [Matrix.one_apply] using h_loc_10976 k j
    simp [value_1, h1]
  have h_loc_17912 : w' (value_1 φ x χ D) = t := by
    have h : value_1 φ x h_loc_14622 D = a ψ' := h_loc_14555.trans dif_105
    rcases h_loc_25190 with h' | h' <;> rw [h', h] <;> simp [h_arg_5051, h_arg_1622]
  have intermediate_field_valuation_condition_holds_3 : s.v n ≠ 0 := (Valuation.ne_zero_iff _).2 (Nat.cast_ne_zero.2 𝒞.ne)
  have h_loc_18485 : w' (n : ℂ) = s.v n := by
    rw [← map_natCast (algebraMap base_field ℂ) n, h_loc_17202 _ (block_fractional_action.algebraMap_mem _), hw]
  have h3 : ∀ i, w' n * w' (𝒞.p b i) ≤ w' (𝒞.p b (𝒞.f none)) := by
    intro i
    have hr : 𝒞.p b i = tangent_minor_cross_identity 𝒞.p 𝒞.f b i * 𝒞.p b (𝒞.f none) := (div_mul_cancel₀ _ hb).symm
    rw [hr, map_mul, ← mul_assoc, h_loc_18485, h_loc_17202 (tangent_minor_cross_identity 𝒞.p 𝒞.f b i) (h_mem_100 i _)]
    calc s.v n * w (tangent_minor_cross_identity 𝒞.p 𝒞.f b i) * w' (𝒞.p b (𝒞.f none)) ≤ 1 * w' (𝒞.p b (𝒞.f none)) := by
          gcongr; exact hn i
      _ = _ := one_mul _
  set Dua_101 : Subfield ℂ := (a : F →+* ℂ).fieldRange ⊓ generated_complex_subfield block_fractional_action (a ∘ T) with h_le_6021
  have h_loc_21635 : Countable Dua_101 := by
    have := countable_algebraic_locus block_fractional_action (a ∘ T)
    exact Function.Injective.countable (f := fun z : Dua_101 => (⟨z.1, (Subfield.mem_inf.1 z.2).2⟩ : generated_complex_subfield block_fractional_action (a ∘ T)))
      fun z z' h => Subtype.ext (by simpa using congrArg Subtype.val h)
  have h_loc_13263 := ((h_loc_22416 K A L W ι G δ n 𝒞).1 Dua_101 h_loc_21635 fun e => Subfield.mem_inf.2
    ⟨⟨algebraMap base_field F (algebraMap L base_field e), by simp⟩, base_mem_algebraic_closure _ (hbase block_fractional_action e)⟩).2.1 has_bounded_polynomial_representation h_loc_14622 hPa
    fun y => Subfield.mem_inf.2 ⟨⟨ψ y, rfl⟩, mem_algebraic_locus_of_relation block_fractional_action (h_loc_25187 y)⟩
  have hsum : 𝒞.up has_bounded_polynomial_representation + c = b := by rw [hc]; abel
  have log_height_add_le_of_finrank_le : ∀ k i, w' n ^ 4 * w' (D k (u i)) ≤ 1 := by
    intro k i
    have h := hAdd W ι 𝒞.p n (𝒞.up has_bounded_polynomial_representation) c (𝒞.f none) w' (D k) 𝒞.integral_matrix_property_3 𝒞.ne (𝒞.prime_cast_ne_zero _) (𝒞.prime_cast_ne_zero _)
      (fun i j hij => by
        obtain ⟨y, hy⟩ := (Subfield.mem_inf.1 (h_loc_13263 i j)).1
        rw [← hy] at hij ⊢
        refine valuation_compatible_derivation_extension hme_102.frame a w' h_arg_5051 (D k) (fun j => ?_) y (by simpa [h_arg_5051] using hij)
        rw [show a (T j) = (a ∘ T) j from rfl, h_loc_10976 k j]
        split_ifs <;> simp)
      (fun i j => h_loc_1476 k _ (h_mem_1224 i j)) (by rw [hsum]; exact h3) (𝒞.f (some i))
    rw [hsum] at h
    exact h
  set β : ℝ≥0 := (s.v n ^ 4)⁻¹ with hβ
  have hcc : ∀ k i, w' (D k (u i)) ≤ β := by
    intro k i
    have h := log_height_add_le_of_finrank_le k i
    rw [h_loc_18485] at h
    rw [hβ, NNReal.le_inv_iff_mul_le (pow_ne_zero _ intermediate_field_valuation_condition_holds_3), mul_comm]
    exact h
  have hchain : ∀ k j, D k (χ (x j)) = ∑ i, D k (u i) * E i (χ (x j)) := by
    intro k j
    have h0 := ((h_loc_4808 (Fin G) u).2 (D k - ∑ i, D k (u i) • E i) _ (h_mem_1955 _ (h_mem_827 (x j)))).1 fun j' => by
      simp [hE, Finset.sum_ite_eq']
    simpa [sub_eq_zero] using h0
  have h_loc_11027 := (uniform_number_field_tuple_estimate K A.coordinate_field_of_two_families g φ x χ D w' β).2 G E (fun k i => D k (u i)) hcc hchain
  have h_mem_250 : ∀ i y, E i (χ y) ∈ block_fractional_action := fun i y =>
    ((h_loc_4808 (Fin G) u).2 (E i) (χ y) (h_mem_1955 _ (h_mem_827 y))).2 block_fractional_action
      (fun j => ⟨h_mem_1977 j, by rw [hE]; split_ifs; exacts [one_mem _, zero_mem _]⟩) (h_mem_827 y)
  have h_loc_18483 : ∀ I : Fin g → Fin G, value_1 φ x χ (E ∘ I) ∈ block_fractional_action := by
    intro I
    refine mul_mem (h_mem_827 φ) ?_
    have h : (Matrix.of fun k j => (E ∘ I) k (χ (x j))) =
        (algebraMap block_fractional_action ℂ).mapMatrix (Matrix.of fun k j => (⟨_, h_mem_250 (I k) (x j)⟩ : block_fractional_action)) := by
      ext; rfl
    rw [h, ← RingHom.map_det]
    exact SetLike.coe_mem _
  have hsup : (Finset.univ.sup fun I : Fin g → Fin G => w' (value_1 φ x χ (E ∘ I))) =
      Finset.univ.sup fun I : Fin g → Fin G => w (value_1 φ x χ (E ∘ I)) :=
    Finset.sup_congr rfl fun I _ => h_loc_17202 _ (h_loc_18483 I)
  rw [h_loc_17912, hsup] at h_loc_11027
  calc s.v n ^ (4 * g) * t ≤ s.v n ^ (4 * g) * (β ^ g * _) := by gcongr
    _ = _ := by rw [← mul_assoc, hβ, inv_pow, ← pow_mul, mul_inv_cancel₀ (pow_ne_zero _ intermediate_field_valuation_condition_holds_3), one_mul]

theorem tangent_of_valuation_conditions : WittHomogeneityHypotheses → arithmetic_dedekind_polynomial_condition → WittPolynomialWitness_1 → ded_100 → exists_compatible_character_at_point → dedekind_place_condition_2 → dedekind_lattice_condition_2 →
    dedekind_field_condition_5 → Tangent_1 := by
  intro hk h_loc_4808 h_loc_4299 uniform_number_field_tuple_estimate h_loc_22416 h_loc_22298 h_loc_4848 hAdd
  unfold Tangent_1 invariant_family_principle invariant_family_principle_1
  intro _ K _ A L _ W ι _ _ G δ n 𝒞 g φ x F _ _ ψ s hψ hx hT w b χ E hb hu hχ hw hwu hn hE
  rw [weighted_local_height, ENNReal.mul_iSup]
  refine iSup_le fun v => ?_
  rw [ENNReal.mul_iSup]
  refine iSup_le fun t => ?_
  rw [ENNReal.mul_iSup]
  refine iSup_le fun hN => ?_
  exact_mod_cast NumberFieldExtensions_2.abelian_variety_field_bound hk h_loc_4808 h_loc_4299 uniform_number_field_tuple_estimate h_loc_22416 h_loc_22298 h_loc_4848 hAdd 𝒞 hψ hx hT w b χ E hb hu hχ hw hwu hn hE v t hN

end w_arith.AbelianHeights_1.RelativeForm_1
