module
public import P.PeriodUniformization_M74610
public import P.GaloisApproximationReindex_M28100
public import P.FiniteUnionLeSum_M19182
public import P.PadicValuationUniformEstimate_M45706

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

noncomputable section
open scoped NNReal BigOperators NumberField
namespace com_125.Field.Quantitative_1
open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone com_125.Field

namespace GaloisAction_11

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem galois_weight_extension_apply {ν : Type} (β : L ≃ₐ[ℚ] L) (a : ν → ℕ → ℝ → ℝ≥0) (i : ν) : galois_weight_extension β a (i, β) = a i := by
  simp [galois_weight_extension]

theorem galois_weight_extension_eq_zero_of_ne {ν : Type} {β τ' : L ≃ₐ[ℚ] L} (h : τ' ≠ β) (a : ν → ℕ → ℝ → ℝ≥0) (i : ν) :
    galois_weight_extension β a (i, τ') = 0 := by
  simp [galois_weight_extension, h]

theorem nonnegative_family_bound_zero_1 (n : ℕ) : nonnegative_function_family_bound n (0 : ℕ → ℝ → ℝ≥0) :=
  ⟨fun _ => measurable_zero, ⟨0, fun _ _ => le_rfl⟩, fun _ _ => le_rfl, fun _ _ => rfl⟩

theorem is_ball_bound_zero (g : FiniteSetWithZeroAndFinset) : g.is_ball_bound (0 : ℕ → ℝ → ℝ≥0) :=
  ⟨fun _ _ _ _ _ _ _ => rfl, fun _ _ _ => rfl⟩

theorem galois_weight_extension_bounds {ν : Type} (n : ℕ) (g : FiniteSetWithZeroAndFinset) (β : L ≃ₐ[ℚ] L) {a : ν → ℕ → ℝ → ℝ≥0}
    (ha : ∀ i, nonnegative_function_family_bound n (a i) ∧ g.is_ball_bound (a i) ∧ ∀ m μ, a i m μ ≤ 1) (t : ν × (L ≃ₐ[ℚ] L)) :
    nonnegative_function_family_bound n (galois_weight_extension β a t) ∧ g.is_ball_bound (galois_weight_extension β a t) ∧ ∀ m μ, galois_weight_extension β a t m μ ≤ 1 := by
  obtain ⟨i, τ'⟩ := t
  by_cases h : τ' = β
  · subst h
    rw [galois_weight_extension_apply]
    exact ha i
  · rw [galois_weight_extension_eq_zero_of_ne h]
    exact ⟨nonnegative_family_bound_zero_1 n, is_ball_bound_zero g, fun _ _ => by simp⟩

theorem arithmetic_point_zero : NumberField.house (0 : L) = 0 := by
  simp [NumberField.house]

theorem arithmetic_point_neg (x : L) : NumberField.house (-x) = NumberField.house x := by
  simp [NumberField.house]

theorem house_galois_smul_le_1 (σ : L ≃ₐ[ℚ] L) (x : 𝓞 L) :
    NumberField.house ((σ • x : 𝓞 L) : L) ≤ NumberField.house (x : L) := by
  have hc : ((σ • x : 𝓞 L) : L) = σ (x : L) := by first | rfl | simp [AlgEquiv.smul_def]
  rw [hc]
  unfold NumberField.house
  refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun φ => ?_
  exact NumberField.norm_embedding_le_house (x : L) (φ.comp (σ : L →+* L))

end GaloisAction_11

theorem padic_valuation_uniform_estimate (L : Type) [Field L] [NumberField L] [IsGalois ℚ L] (hS : galois_field_bound L) :
    ∃ c : ℕ, ∀ (w : FlatUltrafilterModel L) (sc : RationalUltrascale) (g : FiniteSetWithZeroAndFinset), w.ball_scale_condition c sc g →
    ∀ (scaled_pair_sum : L ≃ₐ[ℚ] L) (p : PadicComplexValuation L), ((p.1.P : ℕ) : ℝ) ≤ sc.T →
    ∀ (π : 𝓞 L), p.1.ι π = 0 → π ≠ 0 → NumberField.house (π : L) ≤ sc.T →
      NumberField.house ((π : L)⁻¹) ≤ sc.T →
    ∀ (σ : Type) [Fintype σ] [DecidableEq σ], (Fintype.card w.D : ℝ) * (2 * Fintype.card σ + 1) ≤ sc.T →
    ∀ (S : σ → ValuativeRankOneBounds g) (hi : σ → ℝ), (∀ α, (S α).rooted_direction_relation (hi α)) → (∀ α i, (S α).f i ≤ sc.n) →
    ∀ (s : σ → ℝ), (∀ α, s α = 0 ∨ g.β / sc.T ≤ s α ∧ s α ≤ g.β * sc.T) →
    ∀ (exponents specialize_first_variable : σ → ℕ) [∀ α, NeZero (exponents α)] [∀ α, NeZero (specialize_first_variable α)],
      (∀ α, sc.Y ^ sc.n * (g.β * sc.T) ^ c ≤ specialize_first_variable α) → (∀ α, (specialize_first_variable α : ℝ) * sc.T ^ c ≤ exponents α) →
      (∀ α, 4 * (Fintype.card w.D : ℝ) * w.extension_set_of_finset ^ 3 * NumberField.house (π : L) * (specialize_first_variable α : ℝ) ≤ sc.τ * exponents α) →
      ∑ α, ((Fintype.card w.D : ℝ) * Real.log (exponents α) + (Fintype.card w.D : ℝ) * Real.log (specialize_first_variable α)) ≤ sc.T →
    ∀ (U : ∀ α, characteristic_locus → mem_of_coordinate_extension w.D (exponents α)) (upper_half_plane_quadruple : ∀ α, characteristic_locus → mem_of_coordinate_extension w.D (specialize_first_variable α)), siegel_uniformization_1 (fun ω α => (U α ω, upper_half_plane_quadruple α ω)) →
    ∀ (V : Finset σ → σ ⊕ σ → characteristic_locus → 𝓞 L),
      (∀ A α, V A (.inl α) = if α ∈ A then w.conjugate_integer_family 1 (w.galois_translate scaled_pair_sum (U α) fun o => -(π * w.conjugate_integer_family scaled_pair_sum (upper_half_plane_quadruple α) o))
        else w.conjugate_integer_family 1 (U α)) → (∀ A α, V A (.inr α) = w.conjugate_integer_family 1 (upper_half_plane_quadruple α)) →
      (∀ A, ∀ P' ∈ sc.ω.S, ∃ E : (σ ⊕ σ) × (L ≃ₐ[ℚ] L) → characteristic_locus → ZMod ((P' : ℕ) ^ sc.n),
        w.prime_power_approximation_1 P' sc.n (sc.τ / 4) E (V A)) →
    ∀ x : Finset σ → w.W.M.F,
      (∀ A, w.galois_approximation_condition sc (galois_weight_extension scaled_pair_sum fun k : σ ⊕ σ => k.elim
        (fun α => rank_one_scale_bound g (S α) (hi α) (s α) (p.1.P : ℕ) (g.β * sc.T) 0)
        (fun α => rank_one_scale_bound g (S α) (hi α) (s α) (p.1.P : ℕ) (g.β * sc.T) 1)) (V A) (x A)) →
      dist ((w.exists_alg_closed_valuation_extension p).exists_fixed_tripotent_of_idempotent ((g.β * sc.T).toNNReal • x ∅))
        ((w.exists_alg_closed_valuation_extension p).exists_fixed_tripotent_of_idempotent ((g.β * sc.T).toNNReal • x Finset.univ)) ≤ Fintype.card σ * (g.β / sc.T) := by
  refine ⟨Exists.choose hS, ?_⟩
  set c := Exists.choose hS
  intro w sc g hR scaled_pair_sum p hP π hπ _ _ _ σ _ _ hσ S hi h_le_6888 hf s hs exponents specialize_first_variable _ _ h_le_6392 h_mem_2319 h_loc_14150 exh_100 U upper_half_plane_quadruple hUY
    V hVl hVr hE x hx
  have hβ := g.beta_condition
  have hT : (100 : ℝ) ≤ sc.T := sc.hundred_le_thirtieth_power
  have pol_110 : (1 : ℝ) ≤ sc.T := by linarith
  have h_lt_1167 : 0 < g.β * sc.T := by positivity
  have hK : Real.exp (g.K * g.η) ≤ sc.T := hR.1.2.2.1
  have hn : (sc.n : ℝ) ≤ sc.T := sc.scale_index_le
  have has_matrix_derivative_at_ratio : (0 : ℝ) ≤ Fintype.card w.D := Nat.cast_nonneg _
  have hs0 : ∀ β, 0 ≤ s β := by
    intro β
    rcases hs β with h | h
    · rw [h]
    · exact le_trans (by positivity) h.1
  have h_le_3198 : ∀ β, s β ≤ g.β * sc.T := by
    intro β
    rcases hs β with h | h
    · rw [h]; positivity
    · exact h.2
  set st : σ ⊕ σ → ℕ → ℝ → ℝ≥0 := fun k => k.elim
    (fun α => rank_one_scale_bound g (S α) (hi α) (s α) (p.1.P : ℕ) (g.β * sc.T) 0)
    (fun α => rank_one_scale_bound g (S α) (hi α) (s α) (p.1.P : ℕ) (g.β * sc.T) 1)
  have hb : ∀ k : σ ⊕ σ, nonnegative_function_family_bound sc.n (st k) ∧ g.is_ball_bound (st k) ∧ ∀ m μ, st k m μ ≤ 1 := by
    rintro (β | β)
    · exact com_125.exists_compatible_ball_bound sc.n g p.1.P (S β) (hi β) (hf β) (hs0 β) (h_le_3198 β) 0
    · exact com_125.exists_compatible_ball_bound sc.n g p.1.P (S β) (hi β) (hf β) (hs0 β) (h_le_3198 β) 1
  have one_sub_commutes_ad : ∀ k : σ ⊕ σ, NeZero (com_125.GaloisReduction.sum_index_degree_1 exponents specialize_first_variable k) := by
    rintro (β | β) <;> simp only [com_125.GaloisReduction.sum_index_degree_1, Sum.elim_inl, Sum.elim_inr] <;> infer_instance
  have h_le_7928 : ∀ β, (Fintype.card w.D : ℝ) * Real.log (exponents β) ≤ sc.T ∧
      (Fintype.card w.D : ℝ) * Real.log (specialize_first_variable β) ≤ sc.T := by
    intro β
    have hnn : ∀ β, 0 ≤ (Fintype.card w.D : ℝ) * Real.log (exponents β) + (Fintype.card w.D : ℝ) * Real.log (specialize_first_variable β) :=
      fun β => add_nonneg (mul_nonneg has_matrix_derivative_at_ratio (Real.log_natCast_nonneg _)) (mul_nonneg has_matrix_derivative_at_ratio (Real.log_natCast_nonneg _))
    have h1 := Finset.single_le_sum (f := fun β =>
      (Fintype.card w.D : ℝ) * Real.log (exponents β) + (Fintype.card w.D : ℝ) * Real.log (specialize_first_variable β))
      (fun β _ => hnn β) (Finset.mem_univ β)
    have h2 := mul_nonneg has_matrix_derivative_at_ratio (Real.log_natCast_nonneg (exponents β))
    have h3 := mul_nonneg has_matrix_derivative_at_ratio (Real.log_natCast_nonneg (specialize_first_variable β))
    constructor <;> linarith
  have hQb : ∀ k : σ ⊕ σ, sc.Y ^ sc.n * (g.β * sc.T) ^ c ≤ (com_125.GaloisReduction.sum_index_degree_1 exponents specialize_first_variable k : ℝ) ∧
      (Fintype.card w.D : ℝ) * Real.log (com_125.GaloisReduction.sum_index_degree_1 exponents specialize_first_variable k) ≤ sc.T := by
    rintro (β | β)
    · refine ⟨?_, ?_⟩
      · have h1 := h_le_6392 β
        have h2 := h_mem_2319 β
        have h3 : (specialize_first_variable β : ℝ) ≤ specialize_first_variable β * sc.T ^ c :=
          le_mul_of_one_le_right (Nat.cast_nonneg _) (one_le_pow₀ pol_110)
        simp only [com_125.GaloisReduction.sum_index_degree_1, Sum.elim_inl]
        linarith
      · simpa only [com_125.GaloisReduction.sum_index_degree_1, Sum.elim_inl] using (h_le_7928 β).1
    · simpa only [com_125.GaloisReduction.sum_index_degree_1, Sum.elim_inr] using And.intro (h_le_6392 β) (h_le_7928 β).2
  have h_loc_14487 : ∀ (q : ℕ) [NeZero q],
      (Fintype.card (mem_of_coordinate_extension w.D q) : ℝ) = Real.exp ((Fintype.card w.D : ℝ) * Real.log q) := by
    intro q _
    have hq : (0 : ℝ) < q := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
    rw [← Real.log_pow, Real.exp_log (pow_pos hq _)]
    simp [mem_of_coordinate_extension, Fintype.card_pi, ZMod.card]
  have hVc : ∀ (A : Finset σ) (k : σ ⊕ σ),
      V A k = w.conjugate_integer_family 1 (com_125.Field.Quantitative_1.GaloisReduction.galois_coordinate_family w scaled_pair_sum π A U upper_half_plane_quadruple k) := by
    intro A k
    rcases k with β | β
    · rw [hVl]
      by_cases h_le_3501 : β ∈ A <;> simp only [com_125.Field.Quantitative_1.GaloisReduction.galois_coordinate_family, h_le_3501, ↓reduceIte] <;> rfl
    · rw [hVr]; rfl
  have h_loc_3642 : ∀ (A : Finset σ) (α : σ) (k : σ ⊕ σ), k ≠ .inl α → V (insert α A) k = V A k := by
    intro A α k hk
    rcases k with β | β
    · have eva_108 : β ≠ α := fun h => hk (by rw [h])
      rw [hVl, hVl]
      simp [Finset.mem_insert, eva_108]
    · rw [hVr, hVr]
  have step : ∀ (A : Finset σ) (α : σ), α ∉ A →
      dist ((w.exists_alg_closed_valuation_extension p).exists_fixed_tripotent_of_idempotent ((g.β * sc.T).toNNReal • x A))
        ((w.exists_alg_closed_valuation_extension p).exists_fixed_tripotent_of_idempotent ((g.β * sc.T).toNNReal • x (insert α A))) ≤ g.β / sc.T := by
    intro A α h_le_835
    have h_loc_5002 : siegel_uniformization_1 (exi_114 (U α) (upper_half_plane_quadruple α)) := (joint_iff_marginals_and_independence.1 hUY).1 α
    have h_loc_1831 : siegel_uniformization_1 (U α) := FiniteMeasureModels.siegel_uniformization_fst_of_prod_1 h_loc_5002
    obtain ⟨lo, hi', hlo, h_loc_12016, hhi, h_loc_12721, hdiff⟩ :=
      com_125.filtered_lift_scale_estimate sc g hK hn p.1.P (S α) (hi α) (h_le_6888 α) (hf α) (s α) (hs α)
    have hcard : (Fintype.card w.D : ℝ) *
        Fintype.card (Option ({k : σ ⊕ σ // k ≠ .inl α ∧ k ≠ .inr α} ⊕ Unit)) ≤ sc.T := by
      rw [Fintype.card_congr (com_125.GaloisReduction.split_distinguished_pair α), Fintype.card_sum]
      have : ((Fintype.card σ + Fintype.card σ : ℕ) : ℝ) ≤ 2 * Fintype.card σ + 1 := by push_cast; linarith
      exact (mul_le_mul_of_nonneg_left this has_matrix_derivative_at_ratio).trans hσ
    have h_mem_588 : ∀ ω ω', (fun j : {β // β ≠ α} => (U j ω, upper_half_plane_quadruple j ω)) = (fun j : {β // β ≠ α} => (U j ω', upper_half_plane_quadruple j ω')) →
        ∀ j : {β // β ≠ α}, U j ω = U j ω' ∧ upper_half_plane_quadruple j ω = upper_half_plane_quadruple j ω' := by
      intro ω ω' h j
      have := congrFun h j
      exact ⟨congrArg Prod.fst this, congrArg Prod.snd this⟩
    have h_loc_22292 : (Fintype.card (mem_of_coordinate_extension w.D (specialize_first_variable α)) : ℝ) ≤ Real.exp sc.T := by
      rw [h_loc_14487]; exact Real.exp_le_exp.2 (h_le_7928 α).2
    have h_mem_2028 : (Fintype.card (∀ j : {β // β ≠ α}, mem_of_coordinate_extension w.D (exponents j) × mem_of_coordinate_extension w.D (specialize_first_variable j)) : ℝ) ≤ Real.exp sc.T := by
      have heq : ∏ j : {β // β ≠ α}, ((Fintype.card (mem_of_coordinate_extension w.D (exponents j) × mem_of_coordinate_extension w.D (specialize_first_variable j)) : ℕ) : ℝ) =
          Real.exp (∑ j : {β // β ≠ α},
            ((Fintype.card w.D : ℝ) * Real.log (exponents j) + (Fintype.card w.D : ℝ) * Real.log (specialize_first_variable j))) := by
        rw [Real.exp_sum]
        refine Finset.prod_congr rfl fun j _ => ?_
        rw [Fintype.card_prod, Nat.cast_mul, h_loc_14487, h_loc_14487, Real.exp_add]
      rw [Fintype.card_pi, Nat.cast_prod, heq]
      refine Real.exp_le_exp.2 (le_trans ?_ exh_100)
      refine ((Finset.sum_subtype (Finset.univ.erase α) (p := fun β => β ≠ α) (fun β => by simp)
        (fun β => (Fintype.card w.D : ℝ) * Real.log (exponents β) +
          (Fintype.card w.D : ℝ) * Real.log (specialize_first_variable β))).symm.le).trans ?_
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _) fun β _ _ =>
        add_nonneg (mul_nonneg has_matrix_derivative_at_ratio (Real.log_natCast_nonneg _)) (mul_nonneg has_matrix_derivative_at_ratio (Real.log_natCast_nonneg _))
    have h_loc_369 : siegel_uniformization_1 (fun ω => (U α ω, (fun j : {β // β ≠ α} => (U j ω, upper_half_plane_quadruple j ω)), upper_half_plane_quadruple α ω)) :=
      FiniteMeasureModels.siegel_uniformization_comp_equiv hUY ((Equiv.piSplitAt α fun β => mem_of_coordinate_extension w.D (exponents β) × mem_of_coordinate_extension w.D (specialize_first_variable β)).trans
        { toFun := fun z => (z.1.1, z.2, z.1.2), invFun := fun z => ((z.1, z.2.2), z.2.1),
          left_inv := fun _ => rfl, right_inv := fun _ => rfl })
    have hUc : ∀ k : σ ⊕ σ, siegel_uniformization_1 (com_125.Field.Quantitative_1.GaloisReduction.galois_coordinate_family w scaled_pair_sum π A U upper_half_plane_quadruple k) := by
      rintro (β | β)
      · have hp : siegel_uniformization_1 (exi_114 (U β) (upper_half_plane_quadruple β)) := (joint_iff_marginals_and_independence.1 hUY).1 β
        by_cases h_le_3501 : β ∈ A
        · simp only [com_125.Field.Quantitative_1.GaloisReduction.galois_coordinate_family, h_le_3501, ↓reduceIte]
          obtain ⟨hX, -, hXY⟩ := uniform_pair_iff.1 hp
          exact (Indep.finite_polynomial_system_estimate hX hXY fun y =>
            Equiv.addRight (basis_coordinates_mod (w.is_transcendence_basis_sum_elim scaled_pair_sum) (exponents β) (-(π * exists_uniform_adjoint_residual_bound (w.is_transcendence_basis_sum_elim scaled_pair_sum) y)))).1
        · simp only [com_125.Field.Quantitative_1.GaloisReduction.galois_coordinate_family, h_le_3501, ↓reduceIte]
          exact FiniteMeasureModels.siegel_uniformization_fst_of_prod_1 hp
      · exact FiniteMeasureModels.uniformization_right ((joint_iff_marginals_and_independence.1 hUY).1 β)
    have hF₀ : ∀ b : {k : σ ⊕ σ // k ≠ .inl α ∧ k ≠ .inr α},
        observable_relation (com_125.Field.Quantitative_1.GaloisReduction.galois_coordinate_family w scaled_pair_sum π A U upper_half_plane_quadruple (com_125.GaloisReduction.split_distinguished_pair α (some (.inl b))))
          (fun ω j => (U j ω, upper_half_plane_quadruple j ω) : characteristic_locus → ∀ j : {β // β ≠ α}, mem_of_coordinate_extension w.D (exponents j) × mem_of_coordinate_extension w.D (specialize_first_variable j)) := by
      rintro ⟨k, h1, h2⟩ ω ω' h
      rcases k with β | β
      · have eva_108 : β ≠ α := fun e => h1 (by rw [e])
        obtain ⟨e1, e2⟩ := h_mem_588 ω ω' h ⟨β, eva_108⟩
        have h_loc_19995 : U β ω = U β ω' := e1
        have h_loc_9570 : upper_half_plane_quadruple β ω = upper_half_plane_quadruple β ω' := e2
        show com_125.Field.Quantitative_1.GaloisReduction.galois_coordinate_family w scaled_pair_sum π A U upper_half_plane_quadruple (.inl β) ω =
          com_125.Field.Quantitative_1.GaloisReduction.galois_coordinate_family w scaled_pair_sum π A U upper_half_plane_quadruple (.inl β) ω'
        by_cases h_le_3501 : β ∈ A
        · simp only [com_125.Field.Quantitative_1.GaloisReduction.galois_coordinate_family, h_le_3501, ↓reduceIte, FlatUltrafilterModel.galois_translate, FlatUltrafilterModel.conjugate_integer_family, h_loc_19995, h_loc_9570]
        · simp only [com_125.Field.Quantitative_1.GaloisReduction.galois_coordinate_family, h_le_3501, ↓reduceIte]
          exact h_loc_19995
      · have eva_108 : β ≠ α := fun e => h2 (by rw [e])
        exact (h_mem_588 ω ω' h ⟨β, eva_108⟩).2
    have h_loc_3752 : ∀ P' ∈ sc.ω.S, ∃ E : ({k : σ ⊕ σ // k ≠ .inl α ∧ k ≠ .inr α} ⊕ Unit) × (L ≃ₐ[ℚ] L) → characteristic_locus →
        ZMod ((P' : ℕ) ^ sc.n), w.prime_power_approximation_1 P' sc.n (sc.τ / 4) E (fun γ => w.conjugate_integer_family 1
          (com_125.Field.Quantitative_1.GaloisReduction.galois_coordinate_family w scaled_pair_sum π A U upper_half_plane_quadruple (com_125.GaloisReduction.split_distinguished_pair α (some γ)))) := by
      intro P' hP'
      obtain ⟨E, h_loc_6884⟩ := hE A P' hP'
      obtain ⟨h_loc_22855, h_loc_16582⟩ := h_loc_6884
      refine ⟨fun t => E (com_125.GaloisReduction.split_distinguished_pair α (some t.1), t.2), ?_⟩
      unfold FlatUltrafilterModel.prime_power_approximation_1
      letI : DecidableEq (L ≃ₐ[ℚ] L) := fun a b => Classical.propDecidable (a = b)
      letI : DecidableEq (σ ⊕ σ) := fun a b => Classical.propDecidable (a = b)
      letI : DecidableEq ({k : σ ⊕ σ // k ≠ .inl α ∧ k ≠ .inr α} ⊕ Unit) := fun a b => Classical.propDecidable (a = b)
      have hinj : Function.Injective (fun t : ({k : σ ⊕ σ // k ≠ .inl α ∧ k ≠ .inr α} ⊕ Unit) × (L ≃ₐ[ℚ] L) =>
          (com_125.GaloisReduction.split_distinguished_pair α (some t.1), t.2)) := by
        rintro ⟨γ, τ₁⟩ ⟨γ', τ₂⟩ h
        simp only [Prod.mk.injEq] at h
        obtain ⟨h1, h2⟩ := h
        have := Option.some_injective _ ((com_125.GaloisReduction.split_distinguished_pair α).injective h1)
        rw [this, h2]
      have hU' := siegel_uniformization_1.exists_integral_reindexing h_loc_22855 hinj
      refine ⟨by convert hU' using 1, fun γ τ' => ?_⟩
      have h := h_loc_16582 (com_125.GaloisReduction.split_distinguished_pair α (some γ)) τ'
      rw [hVc A] at h
      exact h
    have hx0 := com_125.Field.Quantitative_1.GaloisReduction.galois_approximation_reindex w sc (com_125.GaloisReduction.split_distinguished_pair α)
      (fun t => (GaloisAction_11.galois_weight_extension_bounds sc.n g scaled_pair_sum hb t).1) (hx A)
    have hx1 := com_125.Field.Quantitative_1.GaloisReduction.galois_approximation_reindex w sc (com_125.GaloisReduction.split_distinguished_pair α)
      (fun t => (GaloisAction_11.galois_weight_extension_bounds sc.n g scaled_pair_sum hb t).1) (hx (insert α A))
    have hV0 : V A (.inl α) = w.conjugate_integer_family 1 (U α) := by rw [hVl]; simp only [h_le_835, ↓reduceIte]
    have hV1 : V (insert α A) (.inl α) = w.conjugate_integer_family 1 (w.galois_translate scaled_pair_sum (U α) fun o => -(π * w.conjugate_integer_family scaled_pair_sum (upper_half_plane_quadruple α) o)) := by
      rw [hVl]; simp only [Finset.mem_insert_self, ↓reduceIte]
    have h_loc_2827 : Loc (V A (.inl α)) := by
      rw [hV0]; exact Loc.comp h_loc_1831.1 (fun z : mem_of_coordinate_extension w.D (exponents α) => exists_uniform_adjoint_residual_bound (w.is_transcendence_basis_sum_elim 1) z)
    have h_loc_6666 : Loc (V (insert α A) (.inl α)) := by
      rw [hV1]
      exact Loc.comp h_loc_5002.1 (fun z : mem_of_coordinate_extension w.D (exponents α) × mem_of_coordinate_extension w.D (specialize_first_variable α) =>
        exists_uniform_adjoint_residual_bound (w.is_transcendence_basis_sum_elim 1) (translate_coordinates (w.is_transcendence_basis_sum_elim scaled_pair_sum) z.1 (-(π * exists_uniform_adjoint_residual_bound (w.is_transcendence_basis_sum_elim scaled_pair_sum) z.2))))
    have hp0 : thi_100 (fun o => V A (.inl α) o ≠ w.conjugate_integer_family 1 (U α) o + (0 : 𝓞 L) * w.conjugate_integer_family 1 (upper_half_plane_quadruple α) o) ≤ sc.τ / 4 := by
      have : thi_100 (fun o => V A (.inl α) o ≠ w.conjugate_integer_family 1 (U α) o + (0 : 𝓞 L) * w.conjugate_integer_family 1 (upper_half_plane_quadruple α) o) = 0 := by
        simp [hV0, thi_100]
      rw [this]; linarith [sc.tau_pos]
    have hp1 : thi_100 (fun o => V (insert α A) (.inl α) o ≠
        w.conjugate_integer_family 1 (U α) o + (scaled_pair_sum⁻¹ • (-π)) * w.conjugate_integer_family 1 (upper_half_plane_quadruple α) o) ≤ sc.τ / 4 := by
      rw [hV1]; exact com_125.Field.Quantitative_1.GaloisReduction.galois_uniform_pair_bound w scaled_pair_sum h_loc_5002 π (h_loc_14150 α)
    have hu0 : p.1.ι (scaled_pair_sum • (0 : 𝓞 L)) = 0 := by rw [_root_.smul_zero, map_zero]
    have hu1 : p.1.ι (scaled_pair_sum • (scaled_pair_sum⁻¹ • (-π))) = 0 := by rw [_root_.smul_inv_smul, map_neg, hπ, neg_zero]
    have hlo_200 : Real.log (1 + NumberField.house ((0 : 𝓞 L) : L)) ≤ sc.T := by
      have h0 : (0 : ℝ) ≤ sc.T := by linarith
      simpa [GaloisAction_11.arithmetic_point_zero] using h0
    have level_ne_one : Real.log (1 + NumberField.house ((scaled_pair_sum⁻¹ • (-π) : 𝓞 L) : L)) ≤ sc.T := by
      have h1 := GaloisAction_11.house_galois_smul_le_1 scaled_pair_sum⁻¹ (-π)
      rw [show ((-π : 𝓞 L) : L) = -(π : L) from rfl, GaloisAction_11.arithmetic_point_neg] at h1
      have h2 := NumberField.house_nonneg ((scaled_pair_sum⁻¹ • (-π) : 𝓞 L) : L)
      have h3 := Real.log_le_sub_one_of_pos
        (show (0 : ℝ) < 1 + NumberField.house ((scaled_pair_sum⁻¹ • (-π) : 𝓞 L) : L) by linarith)
      linarith
    have h_loc_10142 : (fun o : Option ({k : σ ⊕ σ // k ≠ .inl α ∧ k ≠ .inr α} ⊕ Unit) =>
        V A (com_125.GaloisReduction.split_distinguished_pair α o)) = fun o => o.elim (V A (.inl α)) fun β => w.conjugate_integer_family 1
          (com_125.Field.Quantitative_1.GaloisReduction.galois_coordinate_family w scaled_pair_sum π A U upper_half_plane_quadruple (com_125.GaloisReduction.split_distinguished_pair α (some β))) := by
      funext o
      rcases o with _ | β
      · rfl
      · exact hVc A _
    have h_loc_15777 : (fun o : Option ({k : σ ⊕ σ // k ≠ .inl α ∧ k ≠ .inr α} ⊕ Unit) =>
        V (insert α A) (com_125.GaloisReduction.split_distinguished_pair α o)) = fun o => o.elim (V (insert α A) (.inl α)) fun β =>
          w.conjugate_integer_family 1 (com_125.Field.Quantitative_1.GaloisReduction.galois_coordinate_family w scaled_pair_sum π A U upper_half_plane_quadruple (com_125.GaloisReduction.split_distinguished_pair α (some β))) := by
      funext o
      rcases o with _ | β
      · rfl
      · rw [Option.elim_some, h_loc_3642 A α _ ?_, hVc]
        rcases β with ⟨k, h1, h2⟩ | u
        · exact h1
        · simp [com_125.GaloisReduction.split_distinguished_pair]
    rw [h_loc_10142] at hx0
    rw [h_loc_15777] at hx1
    haveI : ∀ β : {k : σ ⊕ σ // k ≠ .inl α ∧ k ≠ .inr α} ⊕ Unit,
        NeZero (com_125.GaloisReduction.sum_index_degree_1 exponents specialize_first_variable (com_125.GaloisReduction.split_distinguished_pair α (some β))) := fun β => one_sub_commutes_ad _
    let integer_index_set : NumberFieldScaleData w sc g c {k : σ ⊕ σ // k ≠ .inl α ∧ k ≠ .inr α} Unit
        (∀ j : {β // β ≠ α}, mem_of_coordinate_extension w.D (exponents j) × mem_of_coordinate_extension w.D (specialize_first_variable j)) (mem_of_coordinate_extension w.D (specialize_first_variable α)) (exponents α)
        (fun β => com_125.GaloisReduction.sum_index_degree_1 exponents specialize_first_variable (com_125.GaloisReduction.split_distinguished_pair α (some β))) :=
      { j := ()
        τ := scaled_pair_sum
        card := hcard
        a := fun t => galois_weight_extension scaled_pair_sum st (com_125.GaloisReduction.split_distinguished_pair α t.1, t.2)
        concatenate_intervals := fun t => (GaloisAction_11.galois_weight_extension_bounds sc.n g scaled_pair_sum hb _).1
        scaled_pair_bound := fun t => (GaloisAction_11.galois_weight_extension_bounds sc.n g scaled_pair_sum hb _).2.1
        le_one := fun t => (GaloisAction_11.galois_weight_extension_bounds sc.n g scaled_pair_sum hb _).2.2
        fin_100 := g.β * sc.T
        beta_le_mul := le_mul_of_one_le_right hβ.le pol_110
        le_scaled_bound := mul_le_mul_of_nonneg_left (by nlinarith) hβ.le
        int := fun m μ => by
          simp only [GaloisAction_11.galois_weight_extension_apply]
          exact com_125.GaloisReduction.rank_one_scale_adjacent_bounds g (S α) (hi α) (s α) p.1.P (hs0 α) h_lt_1167 m μ
        field_tower_derivation_property_of_uniformity := fun m μ hd => by
          simp only [GaloisAction_11.galois_weight_extension_apply] at hd ⊢
          exact (hdiff m μ hd).2
        eq := fun τ' hτ' => by simp only [GaloisAction_11.galois_weight_extension_eq_zero_of_ne hτ']
        X := U α
        T₀ := fun ω j => (U j ω, upper_half_plane_quadruple j ω)
        T₁ := upper_half_plane_quadruple α
        mem_family := h_mem_2028
        local_condition_1 := h_loc_22292
        eventually_norm_sub_fderiv_le_second_variable := h_loc_369
        U := fun β => com_125.Field.Quantitative_1.GaloisReduction.galois_coordinate_family w scaled_pair_sum π A U upper_half_plane_quadruple (com_125.GaloisReduction.split_distinguished_pair α (some β))
        uniform_comparison := fun β => hUc _
        initial_bound_eq := hF₀
        random_variable_refl := fun _ => FiniteMeasureModels.random_variable_relation_refl _
        uniform_power_bounds := fun β => hQb _
        local_galois_condition := h_loc_3752
        index_bounds := ⟨h_mem_2319 α, (h_le_7928 α).1⟩ }
    have h_loc_17340 : integer_index_set.NumberFieldApproximationData lo hi' := by
      intro m μ hd
      simp only [integer_index_set, GaloisAction_11.galois_weight_extension_apply] at hd
      exact (hdiff m μ hd).1
    exact (Exists.choose_spec hS) w sc g hR _ Unit _ _ (exponents α) _ integer_index_set p hP lo hi' hlo h_loc_12016 hhi h_loc_12721 h_loc_17340 0 (scaled_pair_sum⁻¹ • (-π)) hu0 hu1
      hlo_200 level_ne_one (V A (.inl α)) (V (insert α A) (.inl α)) h_loc_2827 h_loc_6666 hp0 hp1 (x A) (x (insert α A)) hx0 hx1
  have chain : ∀ B : Finset σ, dist ((w.exists_alg_closed_valuation_extension p).exists_fixed_tripotent_of_idempotent ((g.β * sc.T).toNNReal • x ∅))
      ((w.exists_alg_closed_valuation_extension p).exists_fixed_tripotent_of_idempotent ((g.β * sc.T).toNNReal • x B)) ≤ B.card * (g.β / sc.T) := by
    intro B
    induction B using Finset.induction_on with
    | empty => simp
    | insert α A hα ih =>
      calc _ ≤ dist ((w.exists_alg_closed_valuation_extension p).exists_fixed_tripotent_of_idempotent ((g.β * sc.T).toNNReal • x ∅)) ((w.exists_alg_closed_valuation_extension p).exists_fixed_tripotent_of_idempotent ((g.β * sc.T).toNNReal • x A)) +
            dist ((w.exists_alg_closed_valuation_extension p).exists_fixed_tripotent_of_idempotent ((g.β * sc.T).toNNReal • x A))
              ((w.exists_alg_closed_valuation_extension p).exists_fixed_tripotent_of_idempotent ((g.β * sc.T).toNNReal • x (insert α A))) := dist_triangle _ _ _
        _ ≤ A.card * (g.β / sc.T) + g.β / sc.T := add_le_add ih (step A α hα)
        _ = (insert α A).card * (g.β / sc.T) := by
          rw [Finset.card_insert_of_notMem hα]; push_cast; ring
  simpa using chain Finset.univ

end com_125.Field.Quantitative_1
