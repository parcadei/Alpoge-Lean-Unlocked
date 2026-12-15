module

public import P.PadicCoefficientBound_M63279
public import P.SeparatedScaleBounds_M23067
public import P.AnalyticMatrixBoundsMono_M00916
public import P.SiegelUniformizationFstOfProd_M67785
public import P.EquivariantBijectionTransfer_M27969
public import P.ExistsBoundAfterMatrixMap_M59365
public import P.SumIndexFamilyExtension_M00115
public import P.InvariantFamilyExponentUpdate_M77347
public import P.SiegelUniformizationSwap_M11666

@[expose] public section

open scoped NNReal BigOperators

noncomputable section

namespace ExtendedRiemannHypothesis_1.CutOutInWeight_1

open com_125 Ari_102 Ari_102.PrimeLocalAnalysis MetricCone ExtendedRiemannHypothesis_1.FiniteIndexData ExtendedRiemannHypothesis_1.CutOutInWeight_1.field_extension_and_tuple_algebraicity

namespace ResidueCounting_1

variable {σ₁ σ₀ : Type} [Fintype σ₁] [DecidableEq σ₁] [Fintype σ₀] [DecidableEq σ₀]

def sum_residue_cell_estimate {w : FlatUltrafilterModel} {sc : RationalUltrascale} {a : σ₁ ⊕ σ₀ → ℕ → ℝ → ℝ≥0} {q : σ₁ ⊕ σ₀ → ℕ} {q' : σ₀ → ℕ}
    [∀ α, NeZero (q α)] [∀ i, NeZero (q' i)] (ζ' : ∀ i, ResidueCellEstimate w sc (q' i) (a (Sum.inr i))) :
    ∀ α, α ∈ sum_index_finset σ₁ σ₀ → ResidueCellEstimate w sc (update_right_exponents q q' α) (a α)
  | Sum.inl _, h => absurd h (by simp [sum_index_finset])
  | Sum.inr i, _ => ζ' i

theorem sum_right_indices (f : σ₁ ⊕ σ₀ → ℝ) : ∑ α ∈ sum_index_finset σ₁ σ₀, f α = ∑ i : σ₀, f (Sum.inr i) := by
  simp [sum_index_finset, Finset.sum_filter, Fintype.sum_sum_type]

theorem sum_repeated_right_indices (N : ℕ) (f : σ₁ ⊕ σ₀ → ℝ) :
    ∑ k : {k : (σ₁ ⊕ σ₀) × Fin N // k.1 ∈ sum_index_finset σ₁ σ₀}, f k.1.1 = N * ∑ i : σ₀, f (Sum.inr i) := by
  rw [← Finset.sum_subtype (Finset.univ.filter fun k : (σ₁ ⊕ σ₀) × Fin N => k.1 ∈ sum_index_finset σ₁ σ₀) (by simp)
    (fun k => f k.1)]
  rw [Finset.sum_filter, Fintype.sum_prod_type, Fintype.sum_sum_type]
  simp [sum_index_finset, Finset.mul_sum]

theorem right_index_sum_bound (N : ℕ) (q bounded_range_condition : σ₁ ⊕ σ₀ → ℕ) [∀ α, NeZero (q α)] [∀ α, NeZero (bounded_range_condition α)]
    (hle : ∀ i, (bounded_range_condition (Sum.inr i) : ℝ) ≤ q (Sum.inr i)) :
    Real.log (Fintype.card (prime_measure_space_1 N (sum_index_finset σ₁ σ₀) q bounded_range_condition)) ≤
      2 * N * ∑ i : σ₀, Real.log (q (Sum.inr i)) := by
  have hpos : ∀ α, (0 : ℝ) < q α := fun α => by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne (q α))
  have h_loc_21222 : ∀ α, (0 : ℝ) < bounded_range_condition α := fun α => by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne (bounded_range_condition α))
  rw [Fintype.card_pi, Nat.cast_prod, Real.log_prod (fun k _ => by
    rw [Fintype.card_prod, ZMod.card, ZMod.card, Nat.cast_mul]; exact (mul_pos (hpos _) (h_loc_21222 _)).ne')]
  calc ∑ k : {k : (σ₁ ⊕ σ₀) × Fin N // k.1 ∈ sum_index_finset σ₁ σ₀},
        Real.log (Fintype.card (ZMod (q k.1.1) × ZMod (bounded_range_condition k.1.1)) : ℝ)
      ≤ ∑ k : {k : (σ₁ ⊕ σ₀) × Fin N // k.1 ∈ sum_index_finset σ₁ σ₀}, 2 * Real.log (q k.1.1) := by
        refine Finset.sum_le_sum fun k _ => ?_
        obtain ⟨⟨α, l⟩, hα⟩ := k
        rcases α with i | i
        · simp [sum_index_finset] at hα
        · rw [Fintype.card_prod, ZMod.card, ZMod.card, Nat.cast_mul,
            Real.log_mul (hpos _).ne' (h_loc_21222 _).ne']
          have := Real.log_le_log (h_loc_21222 _) (hle i)
          simp only
          linarith
    _ = 2 * N * ∑ i : σ₀, Real.log (q (Sum.inr i)) := by
        rw [sum_repeated_right_indices N (fun α => 2 * Real.log (q α)), ← Finset.mul_sum]
        ring

variable {N : ℕ} {q : σ₁ ⊕ σ₀ → ℕ} {q' : σ₀ → ℕ} [∀ α, NeZero (q α)] [∀ i, NeZero (q' i)]

theorem update_right_preserves_left_val (i : σ₁) (l : Fin N) (x : ZMod (q (Sum.inl i))) :
    (((x.val : ℕ) : ZMod (complex_region N (sum_index_finset σ₁ σ₀) q (update_right_exponents q q') (Sum.inl i, l)))).val = x.val := by
  have hB : complex_region N (sum_index_finset σ₁ σ₀) q (update_right_exponents q q') (Sum.inl i, l) = q (Sum.inl i) := by simp [complex_region, sum_index_finset]
  rw [ZMod.val_natCast, hB]
  exact Nat.mod_eq_of_lt (ZMod.val_lt x)

theorem translate_coordinates_bijective {Δ : Type} {σ : Type} (t : Δ → σ × Fin N → ℤ) {Q : σ × Fin N → ℕ} (d : Δ) :
    Function.Bijective fun B : (∀ k, ZMod (Q k)) => translate_residue_coordinates t B d := by
  refine ⟨fun B B' h => ?_, fun B => ⟨fun k => B k - ((t d k : ℤ) : ZMod (Q k)), ?_⟩⟩
  · funext k
    have := congrFun h k
    simpa [translate_residue_coordinates] using this
  · funext k
    simp [translate_residue_coordinates]

theorem shadow_coordinates_compatibility {Δ : Type} (t : Δ → σ₁ × Fin N → ℤ)
    (p : (∀ k : σ₁ × Fin N, ZMod (q (Sum.inl k.1))) × (∀ k : σ₀ × Fin N, ZMod (q' k.1))) (d : Δ) :
    sum_index_residue_coordinates N q q' (translate_residue_coordinates t p.1 d, p.2) = translate_residue_coordinates (shadow_coordinates t) (sum_index_residue_coordinates N q q' p) d := by
  funext k
  rcases k with ⟨i | i, l⟩
  · have hB : complex_region N (sum_index_finset σ₁ σ₀) q (update_right_exponents q q') (Sum.inl i, l) ∣ q (Sum.inl i) := by
      simp [complex_region, sum_index_finset]
    simp only [sum_index_residue_coordinates, translate_residue_coordinates, shadow_coordinates, ZMod.natCast_val]
    rw [ZMod.cast_add hB, ZMod.cast_intCast hB]
  · simp [sum_index_residue_coordinates, translate_residue_coordinates, shadow_coordinates]

end ResidueCounting_1

theorem invariant_projector_estimate (hH : galois_field_measure_condition) : ∃ c : ℕ, ∀ (w : FlatUltrafilterModel), masked_coefficient_condition_1 w.A →
    ∀ (sc : RationalUltrascale) (g : FiniteSetWithZeroAndFinset) (S z : ℝ), AdjointInvariantProjector c sc g S z →
    ∀ (σ₁ σ₀ : Type) [Fintype σ₁] [DecidableEq σ₁] [Fintype σ₀] [DecidableEq σ₀] (N : ℕ)
      (a : σ₁ ⊕ σ₀ → ℕ → ℝ → ℝ≥0) (q Ω : σ₁ ⊕ σ₀ → ℕ) [∀ α, NeZero (q α)], Frame c sc g S z N a q Ω →
    ∀ (J : ∀ α, w.InvariantPairApproximation sc (q α) (a α)) (M : σ₁ ⊕ σ₀ → ℕ), (∀ α, (q α : ℝ) * (g.β * sc.T) ^ c ≤ M α) →
      (∀ α, Real.log (M α) + z ≤ sc.T / 2) →
      (∀ α (Q : ℕ) [NeZero Q], M α ≤ Q → Q ≤ M α * q α → Nonempty (w.InvariantPairApproximation sc Q (a α))) →
    ∀ (q' : σ₀ → ℕ) [∀ i, NeZero (q' i)],
      (∀ i, (5 : ℝ) ^ sc.n * sc.T ^ c ≤ q' i) → (∀ i, (q' i : ℝ) * (g.β * sc.T) ^ (2 * c) ≤ q (Sum.inr i)) →
    ∀ (ζ' : ∀ i, ResidueCellEstimate w sc (q' i) (a (Sum.inr i))),
      (∀ i (X : characteristic_locus → ZMod (q' i)), siegel_uniformization_1 X →
        |isi_100 ((ζ' i).Y X) ^ 2 - profile_comparison sc.n (a (Sum.inr i)) (a (Sum.inr i))| ≤ 1 / sc.T) →
    ∀ (y : Inv_100 w (∀ k : (σ₁ ⊕ σ₀) × Fin N, ZMod (q k.1))) (R D o ε : ℝ),
      (∀ X : characteristic_locus → ∀ k : (σ₁ ⊕ σ₀) × Fin N, ZMod (q k.1), siegel_uniformization_1 X → w.WeightedFiberEstimate (y.Y X) R D o ∧
        dist (y.Y X) (w.invariant_pair_value N J fun k ω => X ω k) ≤
          ε * Real.sqrt ((Fintype.card (σ₁ ⊕ σ₀) * N : ℕ) : ℝ)) →
      1 ≤ R → R ≤ sc.T → 0 ≤ D → D ≤ g.β * sc.T → 0 ≤ o → o ≤ (S ^ 10)⁻¹ → 0 ≤ ε → ε ≤ 1 →
    ∀ (BasePointFreeForms S₁ hle_112 : ℝ), SeparatedScaleBounds BasePointFreeForms S₁ hle_112 →
      2 * R + S ^ 11 * Real.sqrt ((Fintype.card (σ₁ ⊕ σ₀) * N : ℕ) : ℝ) * Real.log sc.T ≤ S₁ →
      1 ≤ g.β * sc.T →
      D - N * ∑ i : σ₀, family_mass sc.n (a (Sum.inr i)) *
          (Real.log (q (Sum.inr i)) - Real.log (q' i) - (2 * c + 1) * Real.log (g.β * sc.T)) +
        ((Fintype.card (σ₁ ⊕ σ₀) * N : ℕ) : ℝ) * g.β * (20 * ε * sc.n * z ^ 2 + 10 / z) ≤ BasePointFreeForms / 10 ^ 9 →
    ∃ (bounded_range_condition : σ₁ ⊕ σ₀ → ℕ) (_ : ∀ α, NeZero (bounded_range_condition α)) (y' : Inv_100 w (∀ k : σ₁ × Fin N, ZMod (q (Sum.inl k.1)))),
      y' = reindexed_siegel_family N q q' bounded_range_condition y (S ^ 10).toNNReal ∧
      SquareCornerBounds y' (Inv_100.wei_100 fun k : σ₁ × Fin N => (J (Sum.inl k.1)).toInv_100)
        ((ε + S ^ 10 * sc.T ^ (-(1 / 4 : ℝ))) * Real.sqrt ((Fintype.card (σ₁ ⊕ σ₀) * N : ℕ) : ℝ)) ∧
      cartier_image_condition y' (2 * R + S ^ 11 * Real.sqrt ((Fintype.card (σ₁ ⊕ σ₀) * N : ℕ) : ℝ) * Real.log sc.T + hle_112)
        (D - N * ∑ i : σ₀, family_mass sc.n (a (Sum.inr i)) *
            (Real.log (q (Sum.inr i)) - Real.log (q' i) - (2 * c + 1) * Real.log (g.β * sc.T)) +
          ((Fintype.card (σ₁ ⊕ σ₀) * N : ℕ) : ℝ) * g.β * (20 * ε * sc.n * z ^ 2 + 10 / z) +
          S₁ ^ 6 * Real.log BasePointFreeForms)
        (o + 2 / sc.T + 2 * hle_112) ∧
      (∀ WeightedIrreducibilityBounds Λ em : ℝ, dist_le_of_observable_family_close y WeightedIrreducibilityBounds Λ em → 2 * N * ∑ i : σ₀, Real.log (q (Sum.inr i)) ≤ WeightedIrreducibilityBounds →
        dist_le_of_observable_family_close y' WeightedIrreducibilityBounds (Λ + 2 * S ^ 10) em) ∧
      (∀ {Q : σ₁ × Fin N → ℕ} [∀ k, NeZero (Q k)] (ξ : Inv_100 w (∀ k, ZMod (Q k))) (δ : ℝ),
        Le combine_residue_blocks ξ y δ → Le combine_residue_families_1 ξ y' δ) ∧
      (∀ {Δ : Type} [Fintype Δ] (ζ : Inv_100 w Δ) (t : Δ → σ₁ × Fin N → ℤ) (δ : ℝ),
        Le (translate_residue_coordinates (shadow_coordinates t)) y ζ δ → Le (translate_residue_coordinates t) y' ζ δ) := by
  obtain ⟨c, hc⟩ := exists_uniform_residue_constant hH
  refine ⟨c, ?_⟩
  intro w hw sc g S z h_loc_4049 σ₁ σ₀ _ _ _ _ N a q Ω _ hF J M h_loc_19743 h_le_2254 h_cont_47 q' _ h_arg_8434 h_loc_10235 ζ' hζ' y R D o ε hy
    hR1 hRT hD0 h_loc_10976 h_le_1001 h_loc_14406 hε0 congruent_one_pow BasePointFreeForms S₁ hle_112 hr hS₁ h_mem_2083 h_loc_15499
  obtain ⟨bounded_range_condition, h_le_7275, -, h_loc_23331, -, height_bound_scaled_monomial⟩ := hc w hw sc g S z h_loc_4049 (σ₁ ⊕ σ₀) N a q Ω hF J M h_loc_19743 h_le_2254 h_cont_47
    (sum_index_finset σ₁ σ₀) (update_right_exponents q q')
    (by
      rintro (i | i) hi
      · simp [sum_index_finset] at hi
      · simpa [update_right_exponents] using h_arg_8434 i)
    (by
      rintro (i | i) hi
      · simp [sum_index_finset] at hi
      · simpa [update_right_exponents] using h_loc_10235 i)
    (ResidueCounting_1.sum_residue_cell_estimate ζ')
    (by
      rintro (i | i) hi X hX
      · simp [sum_index_finset] at hi
      · exact hζ' i X hX)
    y R D o ε hy hR1 hRT hD0 h_loc_10976 h_le_1001 h_loc_14406 hε0 congruent_one_pow
  have hS0 : 0 ≤ S := by linarith [h_loc_4049.one_le_z, h_loc_4049.valuation_bound_of_transcendental_ratio]
  have hρ : (((S ^ 10).toNNReal : ℝ≥0) : ℝ) = S ^ 10 := Real.coe_toNNReal _ (pow_nonneg hS0 10)
  have h_loc_22266 : ∑ α ∈ sum_index_finset σ₁ σ₀, family_mass sc.n (a α) *
        (Real.log (q α) - Real.log (update_right_exponents q q' α) - (2 * c + 1) * Real.log (g.β * sc.T)) =
      ∑ i : σ₀, family_mass sc.n (a (Sum.inr i)) *
        (Real.log (q (Sum.inr i)) - Real.log (q' i) - (2 * c + 1) * Real.log (g.β * sc.T)) :=
    ResidueCounting_1.sum_right_indices _
  refine ⟨bounded_range_condition, h_le_7275, _, rfl, ?_, ?_, ?_, ?_, ?_⟩
  · intro X hX
    have lie_103 : SquareCornerBounds (lift_residue_family N (sum_index_finset σ₁ σ₀) q (update_right_exponents q q') bounded_range_condition y (S ^ 10).toNNReal) _ _ :=
      fun Z int_109 => (height_bound_scaled_monomial Z int_109).1
    have h1 := SquareCornerBounds.push (SquareCornerBounds.exi_108 (padic_coefficient_bound N q q') lie_103) X hX
    have h2 := ModularFiberCounts.sum_index_family_extension N q q'
      (fun k => (ResidueCounting_1.sum_residue_cell_estimate ζ' k.1.1 k.2).toInv_100) (fun α => (J α).toInv_100) X hX
    calc _ ≤ _ := dist_triangle _ _ _
      _ ≤ _ := add_le_add h1 h2
      _ = _ := add_zero _
  · have hlo_118 : cartier_image_condition (lift_residue_family N (sum_index_finset σ₁ σ₀) q (update_right_exponents q q') bounded_range_condition y (S ^ 10).toNNReal) _ _ _ :=
      fun Z int_109 => (height_bound_scaled_monomial Z int_109).2
    rw [h_loc_22266] at hlo_118
    exact cartier_image_push hr hS₁ h_loc_15499 (cartier_image_reindex (padic_coefficient_bound N q q') hlo_118)
  · intro WeightedIrreducibilityBounds Λ em hm h_loc_22687
    have hle : ∀ i, (bounded_range_condition (Sum.inr i) : ℝ) ≤ q (Sum.inr i) := by
      intro i
      have h := h_loc_23331 (Sum.inr i) (by simp [sum_index_finset])
      have h1 : (1 : ℝ) ≤ ((update_right_exponents q q' (Sum.inr i) : ℕ) : ℝ) := by
        exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne _)
      have h2 : (1 : ℝ) ≤ (g.β * sc.T) ^ (2 * c) := one_le_pow₀ h_mem_2083
      have h0 : (0 : ℝ) ≤ bounded_range_condition (Sum.inr i) := Nat.cast_nonneg _
      nlinarith [mul_nonneg h0 (sub_nonneg.2 h1),
        mul_nonneg (mul_nonneg h0 (zero_le_one.trans h1)) (sub_nonneg.2 h2)]
    have hcard := (ResidueCounting_1.right_index_sum_bound N q bounded_range_condition hle).trans h_loc_22687
    have h := analytic_matrix_bounds_push (analytic_matrix_bounds_map_1 (padic_coefficient_bound N q q')
      (ModularFiberCounts.invariant_family_exponent_update N (sum_index_finset σ₁ σ₀) q (update_right_exponents q q') bounded_range_condition y (S ^ 10).toNNReal hm hcard))
    rw [hρ] at h
    exact h
  · intro Q _ ξ δ h
    have h1 := action_le_reindex
      (ModularFiberCounts.sum_index_residue_bound N q q' bounded_range_condition y (S ^ 10).toNNReal ξ δ h) (padic_coefficient_bound N q q')
    refine le_push_of_le (h_loc_16278 := combine_residue_families_1) (fun B p => ?_) h1
    funext k
    simp only [combine_residue_blocks, combine_residue_families_1, sum_index_residue_coordinates]
    rw [ResidueCounting_1.update_right_preserves_left_val]
  · intro Δ _ ζ t δ h
    have h1 := mixed_modulus_family N (sum_index_finset σ₁ σ₀) q (update_right_exponents q q') bounded_range_condition y (S ^ 10).toNNReal ζ (shadow_coordinates t)
      (by
        rintro d ⟨i | i, l⟩ hk
        · simp [sum_index_finset] at hk
        · rfl) δ h
    have hb := ResidueCounting_1.translate_coordinates_bijective (Q := fun k : σ₁ × Fin N => q (Sum.inl k.1)) t
    have h2 := FiniteModelMeasure.equivariant_bijection_transfer h1 (padic_coefficient_bound N q q')
      (act' := fun p d => (translate_residue_coordinates t p.1 d, p.2)) (fun d => (hb d).prodMap Function.bijective_id)
      (ResidueCounting_1.shadow_coordinates_compatibility t)
    exact invariant_product_action (h_loc_16278 := translate_residue_coordinates t) hb (fun p d => rfl) h2

end ExtendedRiemannHypothesis_1.CutOutInWeight_1
