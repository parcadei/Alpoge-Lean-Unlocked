module
public import P.ArithmeticDedekindExtensionCondition_M61307
public import P.ExistsBasisOfAlgebraicAdjoin_M33533
public import P.PlaceOrderMul_M45443
public import P.IntegralExtensionComparison_M32284

@[expose] public section

noncomputable section
namespace w_arith.AbelianHeights_1.Neron_1.dedekind_domain_ideal_bound.dedekind_ideal_condition_13
open NumberField IsDedekindDomain Module KaehlerDifferential prime_abs_value_condition
open scoped Nat

section DifferentialExactness
variable {K V : Type} [Field K] [AddCommGroup V] [Module K V] {n : ℕ}

theorem wedge_linear_combination (O : Subring K) (v : Fin n → V) (α : Fin n → Fin n → K)
    (hα : ∀ i k, α i k ∈ O) : ∃ F ∈ O,
    exteriorPower.ιMulti K n (fun i => ∑ k, α i k • v k) = F • exteriorPower.ιMulti K n v := by
  classical
  have hsum := (exteriorPower.ιMulti K n (M := V)).toMultilinearMap.map_sum (fun i k => α i k • v k)
  simp only [AlternatingMap.coe_multilinearMap] at hsum
  have key : ∀ s : Fin n → Fin n, ∃ F ∈ O,
      exteriorPower.ιMulti K n (fun i => α i (s i) • v (s i)) = F • exteriorPower.ιMulti K n v := by
    intro s
    rw [AlternatingMap.map_smul_univ]
    by_cases hs : Function.Injective s
    · let σ : Equiv.Perm (Fin n) := Equiv.ofBijective s (Finite.injective_iff_bijective.1 hs)
      have h_loc_8438 : (fun i => v (s i)) = v ∘ σ := rfl
      refine ⟨(∏ i, α i (s i)) * ((Equiv.Perm.sign σ : ℤ) : K),
        O.mul_mem (O.prod_mem fun i _ => hα _ _) (intCast_mem O _), ?_⟩
      rw [h_loc_8438, AlternatingMap.map_perm, Units.smul_def, ← Int.cast_smul_eq_zsmul K, smul_smul]
    · have wed_100 : ¬Function.Injective (fun i => v (s i)) := fun h => hs h.of_comp
      exact ⟨0, O.zero_mem, by
        rw [AlternatingMap.map_eq_zero_of_not_injective _ _ wed_100, smul_zero, zero_smul]⟩
  choose F hF heq using key
  exact ⟨∑ s, F s, O.sum_mem fun s _ => hF s, by
    rw [hsum, Finset.sum_smul]; exact Finset.sum_congr rfl fun s _ => heq s⟩

end DifferentialExactness

theorem regular_form_of_integral_differentials {L K : Type} [Field L] [Field K] [Algebra L K] {g : ℕ}
    (O : Subring K) (T : Fin g → K)
    (hlo_136 : ∀ f ∈ O, ∃ a : Fin g → K, (∀ i, a i ∈ O) ∧ D L K f = ∑ i, a i • D L K (T i))
    (ω : ⋀[K]^g Ω[K⁄L]) (h : RegularOn_1 L (O : Set K) ω) :
    ∃ F ∈ O, ω = F • exteriorPower.ιMulti K g (fun i => D L K (T i)) := by
  obtain ⟨n, a, f, hmem, rfl⟩ := h
  have key : ∀ j, ∃ F ∈ O, exteriorPower.ιMulti K g (fun i => D L K (f j i)) =
      F • exteriorPower.ιMulti K g (fun i => D L K (T i)) := by
    intro j
    choose α hα hD using fun i => hlo_136 (f j i) ((hmem j).2 i)
    obtain ⟨F, hF, h_monic_44⟩ := wedge_linear_combination O (fun i => D L K (T i)) α hα
    refine ⟨F, hF, ?_⟩
    rw [← h_monic_44]
    congr 1
    funext i
    exact hD i
  choose F hF heq using key
  refine ⟨∑ j, a j * F j, O.sum_mem fun j _ => O.mul_mem (hmem j).1 (hF j), ?_⟩
  rw [Finset.sum_smul]
  exact Finset.sum_congr rfl fun j _ => by rw [heq j, smul_smul]

section adjoin_base_change_eq_top
variable {L K L' K' : Type} [Field L] [Field K] [Algebra L K] [Field L'] [Field K'] [Algebra L' K']
  [Algebra K K']

theorem adjoin_range_eq_top_of_compositum (j : L →+* L')
    (hj : IsCompositum_1 j (algebraMap L K) (algebraMap L' K') (algebraMap K K')) :
    IntermediateField.adjoin L' (Set.range (algebraMap K K')) = ⊤ := by
  set A := IntermediateField.adjoin L' (Set.range (algebraMap K K'))
  have hsub : Subfield.closure (Set.range (algebraMap L' K') ∪ Set.range (algebraMap K K')) ≤
      A.toSubfield := by
    refine Subfield.closure_le.mpr (Set.union_subset ?_ ?_)
    · rintro _ ⟨l, rfl⟩
      exact A.algebraMap_mem l
    · rintro _ ⟨x, rfl⟩
      exact IntermediateField.subset_adjoin _ _ ⟨x, rfl⟩
  rw [hj.2.2] at hsub
  exact eq_top_iff.mpr fun z _ => hsub (Subfield.mem_top z)

theorem exists_relative_basis [NumberField L] [NumberField L'] {g : ℕ}
    (m₀ : AffineFunctionFieldModel L K g) (j : L →+* L')
    (hj : IsCompositum_1 j (algebraMap L K) (algebraMap L' K') (algebraMap K K'))
    (halg : ∀ x : K, IsAlgebraic L x → x ∈ Set.range (algebraMap L K)) :
    ∃ B : Basis (Fin g) K' Ω[K'⁄L'], ∀ i, B i = D L' K' (algebraMap K K' (m₀.coord i : K)) := by
  letI : Algebra L L' := j.toAlgebra
  letI : Algebra L K' := ((algebraMap K K').comp (algebraMap L K)).toAlgebra
  haveI : IsScalarTower L K K' := IsScalarTower.of_algebraMap_eq fun _ => rfl
  haveI : IsScalarTower L L' K' := IsScalarTower.of_algebraMap_eq fun x => RingHom.congr_fun hj.1 x
  haveI : FiniteDimensional L L' := FiniteDimensional.right ℚ L L'
  have htop := adjoin_range_eq_top_of_compositum j hj
  have h_loc_7392 := AbelianHeightPlaces.is_field_tensor_of_relatively_closed (K := L) (E := K) (F := L')
    fun x hx => halg x hx.isAlgebraic
  have hinj : Function.Injective (Algebra.TensorProduct.productMap (IsScalarTower.toAlgHom L K K')
      (IsScalarTower.toAlgHom L L' K')) :=
    AbelianHeightPlaces.injective_of_is_field h_loc_7392 (Algebra.TensorProduct.productMap _ _).toRingHom
  have hx := transcendence_basis_base_change (fun i => (m₀.coord i : K)) m₀.isTranscendenceBasis
    hinj htop
  exact exists_basis_of_algebraic_adjoin _ hx.1
    (number_field_tower_base_change (fun i => (m₀.coord i : K)) m₀.isTranscendenceBasis.isAlgebraic_field
      htop)

end adjoin_base_change_eq_top

theorem wedge_differentials_smul {L' K' : Type} [Field L'] [Field K'] [Algebra L' K'] {g : ℕ}
    (u : Fin g → K') (u₀ : Fin g → L') (r : ℕ) (hr : (r : K') ≠ 0 ∨ g = 0) :
    exteriorPower.ιMulti K' g (fun i => D L' K' (u i)) = ((r : K') ^ g) •
      exteriorPower.ιMulti K' g (fun i => D L' K' ((u i - algebraMap L' K' (u₀ i)) / r)) := by
  rcases hr with hr | rfl
  · have hinv : ((r : K'))⁻¹ = algebraMap L' K' ((r : L'))⁻¹ := by rw [map_inv₀, map_natCast]
    have hT : (fun i => D L' K' (u i)) =
        fun i => (r : K') • D L' K' ((u i - algebraMap L' K' (u₀ i)) / r) := by
      funext i
      rw [div_eq_mul_inv, hinv, Derivation.leibniz, Derivation.map_algebraMap, smul_zero, zero_add,
        map_sub, Derivation.map_algebraMap, sub_zero, smul_smul, ← hinv, mul_inv_cancel₀ hr,
        one_smul]
    rw [hT, AlternatingMap.map_smul_univ, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  · rw [pow_zero, one_smul]
    congr 1
    funext i
    exact i.elim0

theorem dedekind_ideal_condition_holds_4 : dedekind_domain_ideal_bound.dedekind_ideal_condition_13 := by
  intro h_arg_12851 g M hM L _ _ y F _ _ ρ m m₀ a N₁ δ hy hInt complex_function_pairing halg L' K' _ _ _ _ _ j hj w'
    ⟨directional_valuation_bounds, u₀, r, O, hdvd, idempotent_1, hx0, h_mem_2136, h_loc_84⟩ c hc
  letI : Algebra L L' := j.toAlgebra
  letI : Algebra L K' :=
    ((algebraMap (evaluation_field hM ρ) K').comp (algebraMap L (evaluation_field hM ρ))).toAlgebra
  haveI : IsScalarTower L (evaluation_field hM ρ) K' := IsScalarTower.of_algebraMap_eq fun _ => rfl
  haveI : IsScalarTower L L' K' := IsScalarTower.of_algebraMap_eq fun x => RingHom.congr_fun hj.1 x
  haveI : CharZero K' := charZero_of_injective_algebraMap (algebraMap L' K').injective
  have h_loc_132 : ∀ x : L, algebraMap L K' x = algebraMap L' K' (j x) := fun x => RingHom.congr_fun hj.1 x
  obtain ⟨B, hB⟩ := exists_relative_basis m₀ j hj halg
  have he : exteriorPower.ιMulti K' g B ≠ 0 := exterior_product_basis_ne_zero B
  set κ := algebraMap (evaluation_field hM ρ) K' (m₀.coeff : evaluation_field hM ρ) with h_arg_9161
  have hκ : κ ≠ 0 := by
    rw [h_arg_9161]
    refine (map_ne_zero_iff _ (algebraMap (evaluation_field hM ρ) K').injective).2 ?_
    intro h
    exact m₀.coeff_ne_zero (by simpa using h)
  have h_loc_17345 : m₀.base_change_volume_form L' K' = κ • exteriorPower.ιMulti K' g B := by
    rw [AffineFunctionFieldModel.base_change_volume_form]
    congr 2
    funext i
    exact (hB i).symm
  have h_ne_zero_394 : m₀.base_change_volume_form L' K' ≠ 0 := by
    rw [h_loc_17345]
    exact smul_ne_zero hκ he
  set u : Fin g → K' := fun i => specialized_rank_value hM ρ (directional_valuation_bounds i.succ) / specialized_rank_value hM ρ (directional_valuation_bounds 0)
    with h_arg_6372
  set T : Fin g → K' := fun i => (u i - algebraMap L' K' (u₀ i)) / r with h_arg_13751
  have hr : (r : K') ≠ 0 ∨ g = 0 := by
    rcases Nat.eq_zero_or_pos g with hg | hg
    · exact Or.inr hg
    · refine Or.inl (Nat.cast_ne_zero.2 ?_)
      rintro rfl
      rw [zero_pow hg.ne'] at hdvd
      exact pow_ne_zero _ (Nat.factorial_ne_zero δ) (zero_dvd_iff.1 hdvd)
  have h_loc_14607 := wedge_differentials_smul u u₀ r hr
  set τ := B.det fun i => D L' K' (T i) with h_arg_7988
  have h_loc_10976 : exteriorPower.ιMulti K' g (fun i => D L' K' (T i)) = τ • exteriorPower.ιMulti K' g B :=
    exterior_product_eq_det_smul B _
  have hreg : RegularOn_1 L' (O : Set K') (algebraMap L' K' c • m.base_change_volume_form L' K') :=
    hc O h_loc_84.smooth fun x => O.algebraMap_mem x
  obtain ⟨AuxiliaryHypotheses, hFc, h_lt_1145⟩ := regular_form_of_integral_differentials O.toSubring T h_loc_84.span _ hreg
  have h_mem_2487 := h_arg_12851 g L (evaluation_field hM ρ) m m₀ a L' K' complex_function_pairing
  have hlo_102 : algebraMap L' K' c * algebraMap L' K' (j a) * κ = AuxiliaryHypotheses * τ := by
    apply smul_left_injective K' he
    simp only
    rw [h_mem_2487, h_loc_17345, h_loc_10976, smul_smul, smul_smul, h_loc_132] at h_lt_1145
    rw [smul_smul] at h_lt_1145
    rw [← h_lt_1145, mul_assoc]
  have hy' : (fun b => j (y b)) ≠ 0 := by
    intro h
    apply hy
    funext b
    exact j.injective (by simpa using congrFun h b)
  obtain ⟨b, hyb, -, h_loc_15048⟩ := exists_maximal_finite_place_coordinate w' (fun b => j (y b)) hy'
  have h_ne_zero_121 : j (y b) ≠ 0 := hyb
  have h_ne_zero_1025 : y b ≠ 0 := fun h => h_ne_zero_121 (by simp [h])
  set Y := algebraMap L' K' (j (y b)) with h_arg_7064
  have hY : Y ≠ 0 := (map_ne_zero_iff _ (algebraMap L' K').injective).2 hyb
  set β := (r : K') ^ g * τ / (Y ^ 2 * κ) with h_arg_2672
  have hβ : exteriorPower.ιMulti K' g (fun i => D L' K' (u i)) =
      β • (algebraMap L K' (y b ^ 2) • m₀.base_change_volume_form L' K') := by
    rw [h_loc_14607, h_loc_10976, h_loc_17345, smul_smul, smul_smul, smul_smul, h_loc_132, map_pow, map_pow]
    congr 1
    rw [h_arg_2672, ← h_arg_7064]
    field_simp
  have hI := hInt L' K' b directional_valuation_bounds β h_ne_zero_1025 hx0 h_ne_zero_394 hβ
  let h_loc_1422 : ValuationSubring K' := { O.toSubring with mem_or_inv_mem' := h_loc_84.smooth.1 }
  have hcst : ∀ e : L', w'.valuation L' e ≤ 1 → algebraMap L' K' e ∈ h_loc_1422 :=
    fun e he => (h_loc_84.above e).2 he
  have h_loc_5238 : (N₁ : K') * β ∈ h_loc_1422 := by
    refine mem_valuation_subring_of_integral_adjoin h_loc_1422 _ ?_ _ hI
    rintro t ((((⟨e, rfl⟩ | ⟨eval_complexity_bound, rfl⟩) | ⟨c', rfl⟩) | ⟨c', rfl⟩))
    · exact hcst _ (w'.valuation_le_one ⟨(e : L'), e.2⟩)
    · exact hcst _ (idempotent_1 _ _)
    · show algebraMap L K' (y c' / y b) ∈ h_loc_1422
      rw [h_loc_132, map_div₀]
      exact hcst _ (by simpa using h_loc_15048 c')
    · exact h_mem_2136 c'
  have hz : algebraMap L' K' (c * j a * ((N₁ * r ^ g : ℕ) : L') / j (y b) ^ 2) =
      AuxiliaryHypotheses * ((N₁ : K') * β) := by
    rw [h_arg_2672]
    simp only [map_div₀, map_mul, map_pow, map_natCast, Nat.cast_mul, Nat.cast_pow, ← h_arg_7064]
    field_simp
    linear_combination ((N₁ : K') * (r : K') ^ g) * hlo_102
  have com_102 : w'.valuation L' (c * j a * ((N₁ * r ^ g : ℕ) : L') / j (y b) ^ 2) ≤ 1 :=
    (h_loc_84.above _).1 (hz ▸ O.mul_mem hFc h_loc_5238)
  obtain ⟨q, hq⟩ := hdvd
  have tangent_size_one_of_height_axioms : w'.valuation L' (q : L') ≤ 1 := by simpa using w'.valuation_le_one (q : 𝓞 L')
  refine ⟨b, ?_⟩
  have hsplit : c * j (a * ((N₁ * δ ! ^ (6 * g) : ℕ) : L)) =
      (c * j a * ((N₁ * r ^ g : ℕ) : L') / j (y b) ^ 2) * (q : L') * j (y b) ^ 2 := by
    rw [hq]
    simp only [map_mul, map_pow, map_natCast, Nat.cast_mul, Nat.cast_pow]
    field_simp <;> ring
  rw [hsplit, map_mul, map_mul]
  calc _ ≤ 1 * 1 * w'.valuation L' (j (y b)) ^ 2 := by
        rw [map_pow]; exact mul_le_mul' (mul_le_mul' com_102 tangent_size_one_of_height_axioms) le_rfl
    _ = _ := by rw [one_mul, one_mul]

end w_arith.AbelianHeights_1.Neron_1.dedekind_domain_ideal_bound.dedekind_ideal_condition_13
