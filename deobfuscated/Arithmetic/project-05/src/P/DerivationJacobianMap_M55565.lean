module
public import P.AbsoluteValueExtensionPoint_M73884

@[expose] public section

noncomputable section
namespace w_arith.V.bombieri_lang_height_hypothesis

open Filter FieldExtensionData

private theorem derivation_jacobian_map {K L : Type} [Field K] [CharZero K] [Field L] [CharZero L] {s : ℕ} (f : K →+* L)
    (D : Fin s → Derivation ℚ K K) (D' : Fin s → Derivation ℚ L L) (hD : ∀ a g, D' a (f g) = f (D a g))
    (u : Fin s → K) : der_108 D' (f ∘ u) = f (der_108 D u) := by
  unfold der_108
  rw [RingHom.map_det]
  congr 1
  ext a i
  simp [hD, map_div₀]

private theorem derivation_jacobian_ne_zero_1 {K : Type} [Field K] [CharZero K] {κ : IntermediateField ℚ K} {s : ℕ}
    {D : Fin s → Derivation ℚ K K} {T : Fin s → K} (hD : derivation_coordinate_condition κ D T) : der_108 D T ≠ 0 := by
  have hT : ∀ i, T i ≠ 0 := fun i h => by simpa [h] using hD.2 i i
  have h_loc_21243 : (Matrix.of fun a i => D a (T i) / T i) = Matrix.diagonal fun i => (T i)⁻¹ := by
    ext a i
    rw [Matrix.of_apply, hD.2 a i, Matrix.diagonal_apply]
    split_ifs with h <;> simp [h]
  unfold der_108
  rw [h_loc_21243, Matrix.det_diagonal]
  exact Finset.prod_ne_zero_iff.2 fun i _ => inv_ne_zero (hT i)

private theorem algebraic_over_mapped_coordinate_field {K : Type} [Field K] [CharZero K] {κ : IntermediateField ℚ K} {s : ℕ}
    {T : Fin s → K} (hT : IsTranscendenceBasis κ T) (u : K) :
    IsAlgebraic ((adjoin_coordinates κ T).map (algebraMap K (AlgebraicClosure K)).toRatAlgHom)
      (algebraMap K (AlgebraicClosure K) u) := by
  have hsub : ∀ x ∈ Algebra.adjoin κ (Set.range T), x ∈ adjoin_coordinates κ T := by
    intro x hx
    have hx' : x ∈ (Algebra.adjoin κ (Set.range T)).toSubring := hx
    rw [Algebra.adjoin_eq_ring_closure] at hx'
    refine (Subring.closure_le (t := (adjoin_coordinates κ T).toSubfield.toSubring)).2 ?_ hx'
    rintro y (⟨r, rfl⟩ | ⟨i, rfl⟩)
    · exact (le_sup_left : κ ≤ adjoin_coordinates κ T) r.2
    · exact (le_sup_right : IntermediateField.adjoin ℚ (Set.range T) ≤ adjoin_coordinates κ T)
        (IntermediateField.subset_adjoin ℚ _ ⟨i, rfl⟩)
  have halg : IsAlgebraic (Algebra.adjoin κ (Set.range T)) u := hT.isAlgebraic.isAlgebraic u
  let e : Algebra.adjoin κ (Set.range T) →+*
      ((adjoin_coordinates κ T).map (algebraMap K (AlgebraicClosure K)).toRatAlgHom) :=
    { toFun := fun x => ⟨algebraMap K _ x.1, x.1, hsub x.1 x.2, rfl⟩
      map_one' := by ext; simp
      map_mul' := fun x y => by ext; simp
      map_zero' := by ext; simp
      map_add' := fun x y => by ext; simp }
  refine halg.ringHom_of_comp_eq e (algebraMap K (AlgebraicClosure K)) ?_ ?_
  · intro x y hxy
    have := congrArg Subtype.val hxy
    exact Subtype.ext ((algebraMap K (AlgebraicClosure K)).injective this)
  · ext x
    rfl

theorem absolute_value_valuation_criterion_6 : valuation_extension_of_comparison_and_bound := by
  intro lift limit exists_integral_tuple_of_valuation_bounds is_algebraic_of_is_integral_adjoin K _ _ κ s T D hT hD U
  classical
  by_contra hcon
  let frames : Finset (Fin s → K) × Finset K × ℕ × Finset K → Finset (Fin s → K) := fun q =>
    q.1.filter fun τ => der_108 D τ ≠ 0 ∧ ∀ a, τ a ∈ adjoin_coordinates κ T
  let regular_level_log_bounds : Finset (Fin s → K) × Finset K × ℕ × Finset K → Finset K := fun q =>
    q.2.2.2.filter fun c => c ∈ (⊥ : IntermediateField ℚ K)
  have key : ∀ q : Finset (Fin s → K) × Finset K × ℕ × Finset K, ∃ σ : AbsoluteValueExtensionPoint K, σ.AuxiliarySizeBounds q.2.1 (regular_level_log_bounds q) ∧
      ∀ τ ∈ frames q, ¬ ∀ u ∈ U, ∀ a,
        σ.size (der_108 D (Function.update τ a u) / der_108 D τ) ≤ σ.μ ^ q.2.2.1 ∧
        (σ.μ = 1 → σ.size u = 1 → σ.size (τ a) ≠ 1 →
          σ.size (der_108 D (Function.update τ a u) / der_108 D τ) < 1) := by
    intro q
    by_contra h
    refine hcon ⟨frames q, q.2.1, q.2.2.1, fun τ hτ => (Finset.mem_filter.1 hτ).2, regular_level_log_bounds q,
      fun c hc => (Finset.mem_filter.1 hc).2, fun σ hσ => ?_⟩
    by_contra h'
    exact h ⟨σ, hσ, fun τ hτ hg => h' ⟨τ, hτ, hg⟩⟩
  choose σ h_loc_15316 h_loc_9509 using key
  let 𝔘 : Ultrafilter (Finset (Fin s → K) × Finset K × ℕ × Finset K) := Ultrafilter.of atTop
  have ev : ∀ q₀ : Finset (Fin s → K) × Finset K × ℕ × Finset K, ∀ᶠ q in (𝔘 : Filter _), q₀ ≤ q := fun q₀ => Ultrafilter.of_le _ (eventually_ge_atTop q₀)
  have hA : ∀ g, ∀ᶠ q in 𝔘, g ∈ (σ q).z.A := fun g =>
    (ev (∅, {g}, 0, ∅)).mono fun q hq => (h_loc_15316 q).1 g (hq.2.1 (Finset.mem_singleton_self g))
  obtain ⟨O, hO⟩ := limit K _ 𝔘 σ hA
  let f : K →+* AlgebraicClosure K := algebraMap K (AlgebraicClosure K)
  have hle : ∀ g : K, O.valuation (f g) ≤ 1 ↔ ∃ n : ℕ, ∀ᶠ q in 𝔘, (σ q).size g ≤ (σ q).μ ^ n := fun g =>
    (O.valuation_le_one_iff _).trans (hO g).1
  have hunit : ∀ g : K, O.valuation (f g) = 1 → ∀ᶠ q in 𝔘, (σ q).μ = 1 → (σ q).size g = 1 := by
    intro g hg
    obtain ⟨N, hN⟩ := (hle g).1 hg.le
    have hnot : ¬ ∀ n : ℕ, ∀ᶠ q in 𝔘, (σ q).μ ^ n * (σ q).size g < 1 := fun h => by
      have := (hO g).2.2 h
      rw [hg] at this
      exact lt_irrefl _ this
    obtain ⟨n, hn⟩ := not_forall.1 hnot
    filter_upwards [hN, Ultrafilter.eventually_not.2 hn] with q h1 h2 hμ
    rw [hμ, one_pow] at h1
    rw [hμ, one_pow, one_mul] at h2
    exact le_antisymm h1 (not_lt.1 h2)
  have h_loc_13426 : ∀ g : K, O.valuation (f g) ≠ 1 → ∀ᶠ q in 𝔘, (σ q).size g ≠ 1 := by
    intro g hg
    rcases lt_or_gt_of_ne hg with h | h
    · filter_upwards [(hO g).2.1 h 0] with q hq
      rw [pow_zero, one_mul] at hq
      exact hq.ne
    · have h0 : ¬ ∀ᶠ q in 𝔘, (σ q).size g ≤ (σ q).μ ^ 0 := fun h0 => not_le.2 h ((hle g).2 ⟨0, h0⟩)
      filter_upwards [Ultrafilter.eventually_not.2 h0] with q hq
      rw [pow_zero] at hq
      exact fun h1 => hq h1.le
  have hQ : ∀ r : ℚ, (r : AlgebraicClosure K) ∈ O := by
    intro r
    rw [← map_ratCast f r, ← O.valuation_le_one_iff]
    refine (hle (r : K)).2 ⟨1, (ev (∅, ∅, 0, {(r : K)})).mono fun q hq => ?_⟩
    rw [pow_one]
    refine (h_loc_15316 q).2 _ (Finset.mem_filter.2 ⟨hq.2.2.2 (Finset.mem_singleton_self _), ?_⟩)
    exact IntermediateField.mem_bot.2 ⟨r, by simp⟩
  choose D₁ h_le_6526 using fun a => lift K (D a)
  let K₀ := (adjoin_coordinates κ T).map f.toRatAlgHom
  have hK₀ : ∀ y ∈ K₀, ∃ x ∈ adjoin_coordinates κ T, f x = y := by
    intro y hy
    obtain ⟨x, hx, rfl⟩ := (IntermediateField.mem_map _).1 hy
    exact ⟨x, hx, rfl⟩
  choose h_loc_11587 h_arg_7564 h_mem_2376 using fun u : K =>
    is_algebraic_of_is_integral_adjoin (AlgebraicClosure K) O hQ K₀ (f u) (algebraic_over_mapped_coordinate_field hT u)
  let Ξ : Finset (AlgebraicClosure K) := U.biUnion h_loc_11587 ∪ Finset.univ.image (f ∘ T)
  have h_loc_23822 : ∀ g ∈ Ξ, ∃ x ∈ adjoin_coordinates κ T, f x = g := by
    intro g hg
    rcases Finset.mem_union.1 hg with hg | hg
    · obtain ⟨u, -, hu⟩ := Finset.mem_biUnion.1 hg
      exact hK₀ g (h_arg_7564 u g hu)
    · obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hg
      exact ⟨T i, (le_sup_right : IntermediateField.adjoin ℚ (Set.range T) ≤ adjoin_coordinates κ T)
        (IntermediateField.subset_adjoin ℚ _ ⟨i, rfl⟩), rfl⟩
  have h_loc_2086 : ∀ u : Fin s → K, der_108 D₁ (f ∘ u) = f (der_108 D u) :=
    derivation_jacobian_map f D D₁ fun a g => h_le_6526 a g
  obtain ⟨τ, D', h_mem_2039, h_le_4907, hD', hbound⟩ := exists_integral_tuple_of_valuation_bounds (AlgebraicClosure K) O s D₁ Ξ (f ∘ T)
    (fun a => Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ a)))
    (by rw [h_loc_2086]; exact (map_ne_zero f).2 (derivation_jacobian_ne_zero_1 hD))
  choose τ' h_arg_12220 hτ' using fun a => h_loc_23822 (τ a) (h_mem_2039 a)
  have h_mem_1613 : τ = f ∘ τ' := funext fun a => (hτ' a).symm
  rw [h_mem_1613] at h_le_4907 hD' hbound
  have h_ne_zero_958 : der_108 D τ' ≠ 0 := fun h => h_le_4907 (by rw [h_loc_2086, h, map_zero])
  have h_loc_12721 : ∀ u a, f (der_108 D (Function.update τ' a u) / der_108 D τ') = D' a (f u) / f u := by
    intro u a
    rw [hD', map_div₀, ← h_loc_2086, ← h_loc_2086, Function.comp_update]
  have h_loc_12512 : ∀ u ∈ U, ∀ a, log_derivative_valuation_condition O (O.valuation (f (τ' a)) ≠ 1) (D' a) (f u) := fun u hu a =>
    h_mem_2376 u _ (D' a) fun g hg => hbound a g (Finset.mem_union_left _ (Finset.mem_biUnion.2 ⟨u, hu, hg⟩))
  have hlo_168 : ∀ u ∈ U, ∀ a, ∀ᶠ q in 𝔘,
      (σ q).size (der_108 D (Function.update τ' a u) / der_108 D τ') ≤ (σ q).μ ^ q.2.2.1 ∧
      ((σ q).μ = 1 → (σ q).size u = 1 → (σ q).size (τ' a) ≠ 1 →
        (σ q).size (der_108 D (Function.update τ' a u) / der_108 D τ') < 1) := by
    intro u hu a
    have hL := h_loc_12512 u hu a
    unfold log_derivative_valuation_condition at hL
    rw [← h_loc_12721] at hL
    obtain ⟨N, hN⟩ := (hle _).1 hL.1
    refine Filter.Eventually.and ?_ ?_
    · filter_upwards [hN, ev (∅, ∅, N, ∅)] with q h1 h2
      exact h1.trans (pow_le_pow_right₀ (σ q).one_le h2.2.2.1)
    · by_cases h_loc_5363 : O.valuation (f (τ' a)) = 1
      · filter_upwards [hunit _ h_loc_5363] with q h hμ _ eva_108
        exact absurd (h hμ) eva_108
      · by_cases h_ne_zero_489 : O.valuation (f u) = 1
        · filter_upwards [(hO _).2.1 (hL.2 h_loc_5363 h_ne_zero_489) 0] with q h _ _ _
          simpa using h
        · filter_upwards [h_loc_13426 _ h_ne_zero_489] with q h _ h1
          exact absurd h1 h
  have szp_100 : ∀ᶠ q in 𝔘, ∀ u ∈ U, ∀ a,
      (σ q).size (der_108 D (Function.update τ' a u) / der_108 D τ') ≤ (σ q).μ ^ q.2.2.1 ∧
      ((σ q).μ = 1 → (σ q).size u = 1 → (σ q).size (τ' a) ≠ 1 →
        (σ q).size (der_108 D (Function.update τ' a u) / der_108 D τ') < 1) :=
    (Filter.eventually_all_finset U).2 fun u hu => Filter.eventually_all.2 (hlo_168 u hu)
  have combine_arithmetic_bounds : ∀ᶠ q in 𝔘, τ' ∈ frames q := (ev ({τ'}, ∅, 0, ∅)).mono fun q hq =>
    Finset.mem_filter.2 ⟨hq.1 (Finset.mem_singleton_self _), h_ne_zero_958, h_arg_12220⟩
  obtain ⟨q, tangent_size_one_of_height_axioms, rat_norm_inv_two_le_one⟩ := (szp_100.and combine_arithmetic_bounds).exists
  exact h_loc_9509 q τ' rat_norm_inv_two_le_one tangent_size_one_of_height_axioms

end w_arith.V.bombieri_lang_height_hypothesis
