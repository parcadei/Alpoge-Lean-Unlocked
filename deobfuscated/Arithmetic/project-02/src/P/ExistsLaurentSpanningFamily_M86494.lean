import P.ValuationReductionInTower_M73500

noncomputable section

open scoped LaurentSeries
open IsLocalRing

namespace w_arith.PolynomialLinearAlgebra_1.Genus_1.OppositeUnipotentFactorization.ValuationLinearIndependence_1

open w_arith.PolynomialLinearAlgebra_1.Genus_1 w_arith.PolynomialLinearAlgebra_1.Genus_1.OppositeUnipotentFactorization.NaturalValuation

variable {O K : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [Field K] [Algebra O K]
  [IsFractionRing O K]


theorem exists_laurent_spanning_family {g : ℕ} (C : FixedPairDecomposition K g) (hg : 0 < g)
    (hy : ∀ j ∈ Set.Icc (2 * g) (4 * g), ∃ y ∈ C.ring, laurent_series_condition j y ∧ BoundedFiltration (algebraMap O K).range y)
    (Cb : FixedPairDecomposition (ResidueField O) g) (h_loc_3918 : Cb.theta_value_entry_nonvanishing) (h_loc_16255 : Cb.BlockNormalForm) (h_arg_743 : Cb.ring = valuation_reduction_in_tower C.ring)
    (j N : ℕ) (hj : j ∉ Cb.card_mul_error_le) (h_le_4657 : j ≤ N) (hN : 2 * g ≤ N + 1) :
    ∃ e : O⸨X⸩, e.map (algebraMap O K) ∈ C.ring ∧ (∀ n < -(N : ℤ), e.coeff n = 0) ∧
      ∀ i ∉ Cb.card_mul_error_le, i ≤ N → e.coeff (-(i : ℤ)) = if i = j then 1 else 0 := by
  classical
  set T : Finset ℕ := (Finset.range (N + 1)).filter (· ∉ Cb.card_mul_error_le) with hT
  have hlift : ∀ l : T, ∃ y : O⸨X⸩, y.map (algebraMap O K) ∈ C.ring ∧ y.map (residue O) = Cb.f l ∧
      ∀ n < -(N : ℤ), y.coeff n = 0 := by
    intro l
    have hl := Finset.mem_filter.1 l.2
    have h_ne_zero_180 := Finset.mem_range.1 hl.1
    refine laurent_reduction_of_bounded_filtration C hg hy ?_ N hN ?_
    · rw [← h_arg_743]; exact Algebra.subset_adjoin ⟨l, rfl⟩
    · intro n hn
      have := h_loc_16255 l (n + l) (by omega)
      simpa [FixedPairDecomposition.c] using this
  choose y hyA hyr h_le_2894 using hlift
  let M : Matrix T T O := Matrix.of fun l i => (y l).coeff (-(i : ℤ))
  have hMr : M.map (residue O) = 1 := by
    ext l i
    simp only [M, Matrix.map_apply, Matrix.of_apply, Matrix.one_apply]
    have := congrArg (fun z => HahnSeries.coeff z (-((i : ℕ) : ℤ))) (hyr l)
    simp only [HahnSeries.map_coeff] at this
    rw [this, h_loc_3918.exists_optimal_coeff_minor l (Finset.mem_filter.1 l.2).2 i (Finset.mem_filter.1 i.2).2]
    by_cases h : l = i
    · subst h; simp
    · have h' : (i : ℕ) ≠ l := fun e => h (Subtype.ext e.symm)
      simp [h, h']
  have dif_105 : IsUnit M.det := by
    have h1 : residue O M.det = 1 := by
      rw [RingHom.map_det, RingHom.mapMatrix_apply, hMr, Matrix.det_one]
    exact (IsLocalRing.residue_ne_zero_iff_isUnit _).1 (by rw [h1]; exact one_ne_zero)
  have hinv : M⁻¹ * M = 1 := Matrix.nonsing_inv_mul M dif_105
  let complex_coordinate_transform_1 : T := ⟨j, Finset.mem_filter.2 ⟨Finset.mem_range.2 (by omega), hj⟩⟩
  have h_loc_16179 : ∀ n, (∑ l, HahnSeries.C (M⁻¹ complex_coordinate_transform_1 l) * y l).coeff n = ∑ l, M⁻¹ complex_coordinate_transform_1 l * (y l).coeff n := by
    intro n
    rw [HahnSeries.coeff_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [HahnSeries.C_mul_eq_smul, HahnSeries.coeff_smul, smul_eq_mul]
  refine ⟨∑ l, HahnSeries.C (M⁻¹ complex_coordinate_transform_1 l) * y l, ?_, ?_, ?_⟩
  · have : (∑ l, HahnSeries.C (M⁻¹ complex_coordinate_transform_1 l) * y l).map (algebraMap O K) =
        ∑ l, HahnSeries.C (algebraMap O K (M⁻¹ complex_coordinate_transform_1 l)) * (y l).map (algebraMap O K) := by
      change laurent_series_map_add_hom (algebraMap O K) _ = _
      rw [map_sum]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [map_mul]
      congr 1
      exact HahnSeries.map_C _ _
    rw [this]
    refine Subalgebra.sum_mem _ fun l _ => Subalgebra.mul_mem _ ?_ (hyA l)
    rw [HahnSeries.C_apply, ← algebra_map_eq_single_zero_3]
    exact Subalgebra.algebraMap_mem _ _
  · intro n hn
    rw [h_loc_16179]
    exact Finset.sum_eq_zero fun l _ => by rw [h_le_2894 l n hn, mul_zero]
  · intro i hi nonnegative_scale_3
    have h_mem_2404 : i ∈ T := Finset.mem_filter.2 ⟨Finset.mem_range.2 (by omega), hi⟩
    rw [h_loc_16179]
    have := congrFun (congrFun hinv complex_coordinate_transform_1) ⟨i, h_mem_2404⟩
    rw [Matrix.mul_apply] at this
    simp only [M, Matrix.of_apply] at this
    rw [this, Matrix.one_apply]
    by_cases h : i = j
    · subst h; simp [complex_coordinate_transform_1]
    · have h' : complex_coordinate_transform_1 ≠ ⟨i, h_mem_2404⟩ := fun e => h (congrArg Subtype.val e).symm
      simp [h, h']


private theorem nongap_enumeration {g : ℕ} (G : Finset ℕ) (hG : G.card = g) (h_mem_2016 : ∀ i ∈ G, 1 ≤ i ∧ i < 2 * g) :
    (∀ a : Fin g, Nat.nth (· ∉ G) a ∉ G ∧ Nat.nth (· ∉ G) a < 2 * g) ∧
    Function.Injective (fun a : Fin g => Nat.nth (· ∉ G) a) ∧
    ∀ i < 2 * g, i ∉ G → ∃ a : Fin g, Nat.nth (· ∉ G) a = i := by
  classical
  have hinf : (Set.ofPred (· ∉ G)).Infinite := by
    have : Set.ofPred (· ∉ G) = (↑G : Set ℕ)ᶜ := rfl
    rw [this]; exact G.finite_toSet.infinite_compl
  have h_loc_18314 : Nat.count (· ∉ G) (2 * g) = g := by
    rw [Nat.count_eq_card_filter_range, Finset.filter_not, Finset.card_sdiff]
    have hsub : G ⊆ Finset.range (2 * g) := fun i hi => Finset.mem_range.2 (h_mem_2016 i hi).2
    have : Finset.filter (· ∈ G) (Finset.range (2 * g)) = G := by
      ext i; simp only [Finset.mem_filter, Finset.mem_range]
      exact ⟨fun h => h.2, fun h => ⟨(h_mem_2016 i h).2, h⟩⟩
    rw [this, Finset.card_range, Finset.inter_eq_left.2 hsub, hG]
    omega
  refine ⟨fun a => ⟨Nat.nth_mem_of_infinite hinf a, Nat.nth_lt_of_lt_count (by rw [h_loc_18314]; exact a.2)⟩,
    fun a b h => Fin.ext (Nat.nth_injective hinf h), fun i hi h_le_2694 => ?_⟩
  refine ⟨⟨Nat.count (· ∉ G) i, ?_⟩, Nat.nth_count h_le_2694⟩
  rw [← h_loc_18314]; exact Nat.count_strict_mono h_le_2694 hi

private theorem gap_coeff_vanish {R : Type} [CommRing R] {g : ℕ} (D : FixedPairDecomposition R g) (hD : D.theta_value_entry_nonvanishing)
    (hb : ∀ y : R⸨X⸩, y ∈ D.ring ↔ y = ∑ᶠ l : ℕ, y.coeff (-(l : ℤ)) • D.f l) {y : R⸨X⸩} (hy : y ∈ D.ring) (j : ℕ)
    (hyc : ∀ l ∉ D.card_mul_error_le, y.coeff (-(l : ℤ)) = if l = j then 1 else 0) (hj : j ∉ D.card_mul_error_le) : y = D.f j := by
  rw [(hb y).1 hy, finsum_eq_single _ j]
  · rw [hyc j hj, if_pos rfl, one_smul]
  · intro l hl
    by_cases h_loc_18329 : l ∈ D.card_mul_error_le
    · rw [hD.zero l h_loc_18329, smul_zero]
    · rw [hyc l h_loc_18329, if_neg hl, zero_smul]

private theorem gap_basis_laurent_expansion {g : ℕ} {C : FixedPairDecomposition K g} (hg : 0 < g) (hC : C.theta_value_entry_nonvanishing)
    (hb : ∀ y : K⸨X⸩, y ∈ C.ring ↔ y = ∑ᶠ l : ℕ, y.coeff (-(l : ℤ)) • C.f l)
    (hsurj : ∀ i < 2 * g, i ∉ C.card_mul_error_le → ∃ a : Fin g, Nat.nth (· ∉ C.card_mul_error_le) a = i)
    {y : K⸨X⸩} (hy : y ∈ C.ring) (hei_109 : ∀ n < -((2 * g - 1 : ℕ) : ℤ), y.coeff n = 0) :
    y ∈ Submodule.span K (Set.range fun a : Fin g => C.f (Nat.nth (· ∉ C.card_mul_error_le) a)) := by
  classical
  rw [(hb y).1 hy, finsum_eq_sum_of_support_subset _ (s := Finset.range (2 * g))]
  · refine Submodule.sum_mem _ fun l hl => ?_
    have hl := Finset.mem_range.1 hl
    by_cases h_loc_18329 : l ∈ C.card_mul_error_le
    · rw [hC.zero l h_loc_18329, smul_zero]; exact Submodule.zero_mem _
    · obtain ⟨a, ha⟩ := hsurj l hl h_loc_18329
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨a, by simp [ha]⟩)
  · intro l hl
    simp only [Function.mem_support] at hl
    simp only [Finset.coe_range, Set.mem_Iio]
    by_contra h
    exact hl (by rw [hei_109 _ (by omega), zero_smul])

private theorem map_coeff_of_normalized {R : Type} [CommRing R] (σ : O →+* R) (S : Finset ℕ) {e : O⸨X⸩} {j N : ℕ}
    (h_le_4657 : j ≤ N) (heN : ∀ n < -(N : ℤ), e.coeff n = 0)
    (normalized_weight_parameter_eq : ∀ i ∉ S, i ≤ N → e.coeff (-(i : ℤ)) = if i = j then 1 else 0) :
    ∀ l ∉ S, (e.map σ).coeff (-(l : ℤ)) = if l = j then 1 else 0 := by
  intro l hl
  simp only [HahnSeries.map_coeff]
  by_cases h_ne_zero_180 : l ≤ N
  · rw [normalized_weight_parameter_eq l hl h_ne_zero_180]; split_ifs <;> simp
  · rw [heN _ (by omega), if_neg (by omega), map_zero]

theorem residue_gap_basis_comparison (hS : BoundedPolynomialPresentation) {g : ℕ} (C : FixedPairDecomposition K g) (hg : 0 < g) (hC : C.theta_value_entry_nonvanishing)
    (hy : ∀ j ∈ Set.Icc (2 * g) (4 * g), ∃ y ∈ C.ring, laurent_series_condition j y ∧ BoundedFiltration (algebraMap O K).range y)
    (Cb : FixedPairDecomposition (ResidueField O) g) (h_loc_3918 : Cb.theta_value_entry_nonvanishing) (h_loc_16255 : Cb.BlockNormalForm) (h_arg_743 : Cb.ring = valuation_reduction_in_tower C.ring) :
    ∃ C' : FixedPairDecomposition K g, C'.theta_value_entry_nonvanishing ∧ C'.card_mul_error_le = Cb.card_mul_error_le ∧ C'.ring = C.ring ∧
      ∀ j, ∃ y : O⸨X⸩, y.map (algebraMap O K) = C'.f j ∧ y.map (residue O) = Cb.f j := by
  classical
  set S := Cb.card_mul_error_le with h_loc_17124
  obtain ⟨h_mem_842, h_arg_8319, h_arg_11583⟩ := nongap_enumeration S h_loc_3918.card h_loc_3918.range
  obtain ⟨h_mem_621, h_inj_175, h_arg_7049⟩ := nongap_enumeration C.card_mul_error_le hC.card hC.range
  have h_mem_1359 := (hS.core_identity_2 K g C hC).1
  have hE : ∀ b : Fin g, ∃ e : O⸨X⸩, e.map (algebraMap O K) ∈ C.ring ∧
      (∀ n < -((2 * g - 1 : ℕ) : ℤ), e.coeff n = 0) ∧
      ∀ i ∉ S, i ≤ 2 * g - 1 → e.coeff (-(i : ℤ)) = if i = Nat.nth (· ∉ S) b then 1 else 0 := fun b =>
    exists_laurent_spanning_family C hg hy Cb h_loc_3918 h_loc_16255 h_arg_743 _ _ (h_mem_842 b).1 (by have := (h_mem_842 b).2; omega) (by omega)
  choose e h_mem_1801 heN normalized_weight_parameter_eq using hE
  set E : Fin g → K⸨X⸩ := fun b => (e b).map (algebraMap O K) with h_loc_18443
  have hlo_107 : ∀ b, ∀ l ∉ S, (E b).coeff (-(l : ℤ)) = if l = Nat.nth (· ∉ S) b then 1 else 0 := fun b =>
    map_coeff_of_normalized _ S (by have := (h_mem_842 b).2; omega) (heN b) (normalized_weight_parameter_eq b)
  set V := Submodule.span K (Set.range fun a : Fin g => C.f (Nat.nth (· ∉ C.card_mul_error_le) a)) with hV
  have h_le_6567 : Submodule.span K (Set.range E) ≤ V := by
    rw [Submodule.span_le]
    rintro _ ⟨b, rfl⟩
    refine gap_basis_laurent_expansion hg hC h_mem_1359 h_arg_7049 (h_mem_1801 b) fun n hn => ?_
    simp only [h_loc_18443, HahnSeries.map_coeff, heN b n hn, map_zero]
  have h_linIndep_37 : LinearIndependent K E := by
    rw [Fintype.linearIndependent_iff]
    intro β hβ b
    have := congrArg (fun z : K⸨X⸩ => z.coeff (-((Nat.nth (· ∉ S) b : ℕ) : ℤ))) hβ
    simp only [HahnSeries.coeff_sum, HahnSeries.coeff_smul, smul_eq_mul, HahnSeries.coeff_zero] at this
    rw [Finset.sum_eq_single b] at this
    · rw [hlo_107 b _ (h_mem_842 b).1, if_pos rfl, mul_one] at this; exact this
    · intro b' _ hb'
      rw [hlo_107 b' _ (h_mem_842 b).1, if_neg (fun h => hb' (h_arg_8319 h).symm), mul_zero]
    · simp
  have hlo_136 : Submodule.span K (Set.range E) = V := by
    have : FiniteDimensional K V := FiniteDimensional.span_of_finite K (Set.finite_range _)
    refine Submodule.eq_of_le_of_finrank_le h_le_6567 ?_
    rw [finrank_span_eq_card h_linIndep_37]
    exact finrank_range_le_card (R := K) (fun a : Fin g => C.f (Nat.nth (· ∉ C.card_mul_error_le) a))
  have hunit : IsUnit (C.laurent_finite_functional (AlgEquiv.refl : K⸨X⸩ ≃ₐ[K] K⸨X⸩) S) := by
    rw [isUnit_iff_ne_zero]
    intro h0
    obtain ⟨v, height_cons_one_le_sum, wed_100⟩ := Matrix.exists_vecMul_eq_zero_iff.2 h0
    apply height_cons_one_le_sum
    set w := ∑ a, v a • C.f (Nat.nth (· ∉ C.card_mul_error_le) a) with hw
    have hwV : w ∈ Submodule.span K (Set.range E) := by
      rw [hlo_136]
      exact Submodule.sum_mem _ fun a _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨a, rfl⟩)
    obtain ⟨β, hβ⟩ := (Submodule.mem_span_range_iff_exists_fun K).1 hwV
    have h_ne_zero_1056 : β = 0 := by
      funext b
      have h1 := congrFun wed_100 b
      simp only [Matrix.vecMul, dotProduct, FixedPairDecomposition.laurent_finite_functional, Matrix.of_apply, AlgEquiv.coe_refl, id_eq,
        Pi.zero_apply] at h1
      have h2 := congrArg (fun z : K⸨X⸩ => z.coeff (-((Nat.nth (· ∉ S) b : ℕ) : ℤ))) hβ
      simp only [hw, HahnSeries.coeff_sum, HahnSeries.coeff_smul, smul_eq_mul] at h2
      rw [Finset.sum_eq_single b] at h2
      · rw [hlo_107 b _ (h_mem_842 b).1, if_pos rfl, mul_one] at h2
        rw [h2]
        simpa using h1
      · intro b' _ hb'
        rw [hlo_107 b' _ (h_mem_842 b).1, if_neg (fun h => hb' (h_arg_8319 h).symm), mul_zero]
      · simp
    have hw0 : w = 0 := by rw [← hβ, h_ne_zero_1056]; simp
    funext a
    have := congrArg (fun z : K⸨X⸩ => z.coeff (-((Nat.nth (· ∉ C.card_mul_error_le) a : ℕ) : ℤ))) hw0
    simp only [hw, HahnSeries.coeff_sum, HahnSeries.coeff_smul, smul_eq_mul, HahnSeries.coeff_zero] at this
    rw [Finset.sum_eq_single a] at this
    · rw [hC.exists_optimal_coeff_minor _ (h_mem_621 a).1 _ (h_mem_621 a).1, if_pos rfl, mul_one] at this; exact this
    · intro a' _ ha'
      rw [hC.exists_optimal_coeff_minor _ (h_mem_621 a').1 _ (h_mem_621 a).1, if_neg (fun h => ha' (h_inj_175 h).symm), mul_zero]
    · simp
  obtain ⟨C', hC', h_loc_11985, hiso⟩ := (hS.move K g C 1 AlgEquiv.refl S hC (hS.submodule_eq_2 K).1
    ⟨h_loc_3918.card, h_loc_3918.range⟩).1 hunit
  have h_loc_16034 : C'.ring = C.ring := by
    rw [← hiso.2]
    ext x
    simp [Subalgebra.mem_map]
  have h_loc_9694 := (hS.core_identity_2 K g C' hC').1
  have h_loc_20001 := (hS.core_identity_2 (ResidueField O) g Cb h_loc_3918).1
  refine ⟨C', hC', h_loc_11985, h_loc_16034, fun j => ?_⟩
  by_cases hj : j ∈ S
  · refine ⟨0, ?_, ?_⟩
    · rw [hC'.zero j (h_loc_11985 ▸ hj)]; ext; simp
    · rw [h_loc_3918.zero j hj]; ext; simp
  · obtain ⟨e, h_mem_1801, heN, normalized_weight_parameter_eq⟩ := exists_laurent_spanning_family C hg hy Cb h_loc_3918 h_loc_16255 h_arg_743 j (max j (2 * g - 1)) hj
      (le_max_left _ _) (by omega)
    refine ⟨e, ?_, ?_⟩
    · refine gap_coeff_vanish C' hC' h_loc_9694 (h_loc_16034 ▸ h_mem_1801) j ?_ (h_loc_11985 ▸ hj)
      rw [h_loc_11985]
      exact map_coeff_of_normalized _ S (le_max_left _ _) heN normalized_weight_parameter_eq
    · refine gap_coeff_vanish Cb h_loc_3918 h_loc_20001 (h_arg_743 ▸ ⟨e, h_mem_1801, rfl⟩) j ?_ hj
      exact map_coeff_of_normalized _ S (le_max_left _ _) heN normalized_weight_parameter_eq

end w_arith.PolynomialLinearAlgebra_1.Genus_1.OppositeUnipotentFactorization.ValuationLinearIndependence_1
