module
public import P.DedekindDomainCondition_M09743

@[expose] public section

noncomputable section

namespace w_arith.AbelianHeights_1.Neron_1.number_ring_factorization

open NumberField IsDedekindDomain

theorem number_ring_factorization_of_local_data (hF : dedekind_index_condition) (hA : dedekind_domain_condition_19) (hV : exists_prime_over_with_valuation_localization)
    (hW : mem_valuation_subring_iff_place_le_one) (hI : algebraic_independence_compositum_base_change) : number_ring_factorization := by
  intro L K _ _ _ _ g w O T hO L' K' _ _ _ _ _ _ w' hc hw
  obtain ⟨⟨com_102, h_arg_5720, h_mem_2241⟩, h_loc_11385, hmem, hindep, hlo_136⟩ := hO
  set A := Algebra.adjoin (𝓞 L') (algebraMap K K' '' (O : Set K)) with h_arg_14139
  obtain ⟨h_arg_8886, h_arg_6008, h_ne_zero_421⟩ := hA L K L' K' w w' O h_mem_2241 h_arg_5720 h_loc_11385 hc hw
  have hinj : Function.Injective (algebraMap (𝓞 L') K') := by
    rw [IsScalarTower.algebraMap_eq (𝓞 L') L' K']
    exact (algebraMap L' K').injective.comp (FaithfulSMul.algebraMap_injective _ _)
  obtain ⟨P, hP, hPQ, h_loc_2047⟩ :=
    hV hF (𝓞 L') K' A w'.asIdeal hinj w'.isMaximal w'.ne_bot
      (Ideal.finiteQuotientOfFreeOfNeBot w'.asIdeal w'.ne_bot) h_arg_8886 h_arg_6008 h_ne_zero_421
  have hunit : ∀ y : P.primeCompl, IsUnit (A.val y) := fun y => by
    refine isUnit_iff_ne_zero.mpr fun h => y.2 ?_
    rw [show (y : A) = 0 from Subtype.ext h]
    exact P.zero_mem
  let ι : Localization.AtPrime P →ₐ[𝓞 L'] K' := IsLocalization.liftAlgHom (M := P.primeCompl) hunit
  have hι : ∀ a : A, ι (algebraMap A _ a) = a := fun a => IsLocalization.lift_eq hunit a
  have h_loc_4042 : ∀ (a : A) (s : P.primeCompl), ι (IsLocalization.mk' _ a s) = (a : K') / (s : K') := by
    intro a s
    have hs : ((s : A) : K') ≠ 0 := (hunit s).ne_zero
    have h := congrArg ι (IsLocalization.mk'_spec (Localization.AtPrime P) a s)
    rw [map_mul, hι, hι] at h
    exact eq_div_of_mul_eq hs h
  have h_inj_60 : Function.Injective ι := by
    rw [injective_iff_map_eq_zero ι]
    intro x hx
    obtain ⟨⟨a, s⟩, rfl⟩ := IsLocalization.mk'_surjective P.primeCompl x
    dsimp only at hx ⊢
    rw [h_loc_4042, div_eq_zero_iff] at hx
    rcases hx with h | h
    · rw [show a = 0 from Subtype.ext h, IsLocalization.mk'_zero]
    · exact absurd h (hunit s).ne_zero
  have h_mem_823 : ∀ x ∈ A, x ∈ ι.range := fun x hx => (AlgHom.mem_range ι).mpr ⟨algebraMap A _ ⟨x, hx⟩, hι _⟩
  have hφA : ∀ x ∈ O, algebraMap K K' x ∈ A := fun x hx => Algebra.subset_adjoin ⟨x, hx, rfl⟩
  have nonvanishing_on_closed_ball_of_frequently : Subfield.closure (A : Set K') = ⊤ := by
    rw [eq_top_iff, ← hc.2.2, Subfield.closure_le]
    rintro _ (⟨l, rfl⟩ | ⟨k, rfl⟩)
    · obtain ⟨a, b, -, rfl⟩ := IsFractionRing.div_surjective (A := 𝓞 L') l
      rw [map_div₀]
      refine Subfield.div_mem _ (Subfield.subset_closure ?_) (Subfield.subset_closure ?_) <;>
        rw [← IsScalarTower.algebraMap_apply] <;> exact A.algebraMap_mem _
    · rcases com_102 k with hk | hk
      · exact Subfield.subset_closure (hφA k hk)
      · rw [← inv_inv k, map_inv₀]
        exact Subfield.inv_mem _ (Subfield.subset_closure (hφA _ hk))
  have h_loc_19293 : ∀ x : K', ∃ a ∈ A, ∃ b ∈ A, a / b = x := by
    intro x
    have hx : x ∈ Subfield.closure (A : Set K') := by rw [nonvanishing_on_closed_ball_of_frequently]; exact Subfield.mem_top x
    rw [Subfield.mem_closure_iff] at hx
    obtain ⟨a, ha, b, hb, rfl⟩ := hx
    have aev_102 : Subring.closure (A : Set K') = A.toSubring := Subring.closure_eq A.toSubring
    rw [aev_102] at ha hb
    exact ⟨a, ha, b, hb, rfl⟩
  have h_loc_20779 : ∀ x : K', x ∈ ι.range ∨ x⁻¹ ∈ ι.range := by
    intro x
    obtain ⟨a, ha, b, hb, rfl⟩ := h_loc_19293 x
    obtain ⟨c, hc' | hc'⟩ :=
      ValuationRing.cond (algebraMap A (Localization.AtPrime P) ⟨a, ha⟩) (algebraMap A _ ⟨b, hb⟩)
    · right
      by_cases ha0 : a = 0
      · simp [ha0]
      · have h := congrArg ι hc'
        simp only [map_mul, hι] at h
        exact (AlgHom.mem_range ι).mpr ⟨c, by rw [inv_div, ← h, mul_div_cancel_left₀ _ ha0]⟩
    · left
      by_cases analytic_polynomial_condition_of_special_linear : b = 0
      · simp [analytic_polynomial_condition_of_special_linear]
      · have h := congrArg ι hc'
        simp only [map_mul, hι] at h
        exact (AlgHom.mem_range ι).mpr ⟨c, by rw [← h, mul_div_cancel_left₀ _ analytic_polynomial_condition_of_special_linear]⟩
  let GermExpressionBound : K' → Prop := fun f => ∃ c : Fin g → K', (∀ i, c i ∈ ι.range) ∧
    KaehlerDifferential.D L' K' f = ∑ i, c i • KaehlerDifferential.D L' K' (algebraMap K K' (T i))
  have h_loc_25145 : ∀ f h, GermExpressionBound f → GermExpressionBound h → GermExpressionBound (f + h) := by
    rintro f h ⟨c, hc1, nor_101⟩ ⟨d, exists_normalized_moment_derivative, has_deriv_at_linear_mul_difference⟩
    refine ⟨c + d, fun i => add_mem (hc1 i) (exists_normalized_moment_derivative i), ?_⟩
    simp only [map_add, nor_101, has_deriv_at_linear_mul_difference, Pi.add_apply, add_smul, Finset.sum_add_distrib]
  have h_loc_23907 : ∀ f h, f ∈ ι.range → h ∈ ι.range → GermExpressionBound f → GermExpressionBound h → GermExpressionBound (f * h) := by
    rintro f h hf hh ⟨c, hc1, nor_101⟩ ⟨d, exists_normalized_moment_derivative, has_deriv_at_linear_mul_difference⟩
    refine ⟨fun i => f * d i + h * c i,
      fun i => add_mem (mul_mem hf (exists_normalized_moment_derivative i)) (mul_mem hh (hc1 i)), ?_⟩
    rw [Derivation.leibniz, nor_101, has_deriv_at_linear_mul_difference, Finset.smul_sum, Finset.smul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [add_smul, mul_smul]
  have h_mem_1862 : ∀ s, s⁻¹ ∈ ι.range → GermExpressionBound s → GermExpressionBound s⁻¹ := by
    rintro s hs ⟨c, hc1, nor_101⟩
    refine ⟨fun i => -s⁻¹ ^ 2 * c i, fun i => mul_mem (neg_mem (pow_mem hs 2)) (hc1 i), ?_⟩
    rw [Derivation.leibniz_inv, nor_101, Finset.smul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [mul_smul]
  have h_loc_17931 : ∀ r : 𝓞 L', GermExpressionBound (algebraMap (𝓞 L') K' r) := by
    intro r
    refine ⟨0, fun i => zero_mem _, ?_⟩
    rw [IsScalarTower.algebraMap_apply (𝓞 L') L' K', Derivation.map_algebraMap]
    simp
  have h_mem_2040 : ∀ o ∈ O, GermExpressionBound (algebraMap K K' o) := by
    intro o ho
    obtain ⟨a, harnack_imaginary_part, polynomial_differentiation⟩ := hlo_136 o ho
    letI : Algebra L K' := ((algebraMap K K').comp (algebraMap L K)).toAlgebra
    haveI : IsScalarTower L K K' := IsScalarTower.of_algebraMap_eq fun x => rfl
    haveI : IsScalarTower L L' K' := IsScalarTower.of_algebraMap_eq fun x => RingHom.congr_fun hc.1 x
    haveI : SMulCommClass L' K K' := ⟨fun a b c => by simp only [Algebra.smul_def]; ring⟩
    refine ⟨fun i => algebraMap K K' (a i), fun i => h_mem_823 _ (hφA _ (harnack_imaginary_part i)), ?_⟩
    have h := congrArg (KaehlerDifferential.map L L' K K') polynomial_differentiation
    rw [KaehlerDifferential.map_D, map_sum] at h
    rw [h]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul, KaehlerDifferential.map_D, algebraMap_smul]
  have hSA : ∀ x ∈ A, GermExpressionBound x := by
    intro x hx
    induction hx using Algebra.adjoin_induction with
    | mem x hx =>
      obtain ⟨o, ho, rfl⟩ := hx
      exact h_mem_2040 o ho
    | algebraMap r => exact h_loc_17931 r
    | add x y _ _ hx hy => exact h_loc_25145 x y hx hy
    | mul x y hx' hy' hx hy => exact h_loc_23907 x y (h_mem_823 x hx') (h_mem_823 y hy') hx hy
  refine ⟨ι.range, ⟨⟨h_loc_20779, ?_, ?_⟩, ?_, fun i => h_mem_823 _ (hφA _ (hmem i)), hI L K L' K' T hc hindep, ?_⟩,
    fun x hx => h_mem_823 _ (hφA x hx)⟩
  · haveI : Algebra.EssFiniteType A (Localization.AtPrime P) :=
      Algebra.EssFiniteType.of_isLocalization _ P.primeCompl
    haveI : Algebra.EssFiniteType (𝓞 L') (Localization.AtPrime P) :=
      Algebra.EssFiniteType.comp (𝓞 L') A _
    exact (Algebra.EssFiniteType.iff_of_algEquiv (AlgEquiv.ofInjective ι h_inj_60)).mp inferInstance
  · haveI : Algebra.FormallySmooth A (Localization.AtPrime P) :=
      Algebra.FormallySmooth.of_isLocalization P.primeCompl
    haveI : Algebra.FormallySmooth (𝓞 L') (Localization.AtPrime P) :=
      Algebra.FormallySmooth.comp (𝓞 L') A _
    exact Algebra.FormallySmooth.of_equiv (AlgEquiv.ofInjective ι h_inj_60)
  · intro c
    let V : ValuationSubring L' :=
      { (ι.range.toSubring).comap (algebraMap L' K') with
        mem_or_inv_mem' := fun x => by
          rcases h_loc_20779 (algebraMap L' K' x) with h | h
          · exact Or.inl h
          · exact Or.inr (show algebraMap L' K' x⁻¹ ∈ ι.range by rw [map_inv₀]; exact h) }
    refine hW L' w' V (fun r => ?_) (fun r hr x hx h1 => ?_) c
    · have h := ι.range.algebraMap_mem r
      rw [IsScalarTower.algebraMap_apply (𝓞 L') L' K'] at h
      exact h
    · have hx' : algebraMap L' K' x ∈ ι.range := hx
      obtain ⟨y, hy⟩ := (AlgHom.mem_range ι).mp hx'
      have h_loc_13194 : algebraMap (𝓞 L') A r ∈ P := by
        rw [← Ideal.mem_comap, hPQ]
        exact hr
      have h2 : algebraMap (𝓞 L') K' r * algebraMap L' K' x = 1 := by
        rw [IsScalarTower.algebraMap_apply (𝓞 L') L' K', ← map_mul]
        exact (congrArg (algebraMap L' K') h1).trans (map_one _)
      have h_prime_15 : IsUnit (algebraMap (𝓞 L') (Localization.AtPrime P) r) := by
        refine isUnit_iff_exists_inv.mpr ⟨y, h_inj_60 ?_⟩
        rw [map_mul, map_one, hy, AlgHom.commutes, h2]
      rw [IsScalarTower.algebraMap_apply (𝓞 L') A (Localization.AtPrime P)] at h_prime_15
      exact (IsLocalization.AtPrime.isUnit_to_map_iff _ P _).mp h_prime_15 h_loc_13194
  · intro f hf
    obtain ⟨z, rfl⟩ := (AlgHom.mem_range ι).mp hf
    obtain ⟨⟨a, s⟩, rfl⟩ := IsLocalization.mk'_surjective P.primeCompl z
    dsimp only
    have h_mem_1493 : ((s : A) : K')⁻¹ ∈ ι.range :=
      (AlgHom.mem_range ι).mpr ⟨IsLocalization.mk' _ (1 : A) s, by rw [h_loc_4042]; simp⟩
    rw [h_loc_4042, div_eq_mul_inv]
    exact h_loc_23907 _ _ (h_mem_823 _ a.2) h_mem_1493 (hSA _ a.2) (h_mem_1862 _ h_mem_1493 (hSA _ s.1.2))

end w_arith.AbelianHeights_1.Neron_1.number_ring_factorization
