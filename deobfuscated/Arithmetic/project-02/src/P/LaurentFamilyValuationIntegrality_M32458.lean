import P.ModelLiftingPrinciples_M31198
import P.PowLePowOfOneLe_M97362
import P.LocalMatrixBoundIteration_M08630
import P.ExistsSeparablePolynomialRelation_M82349
import P.PolynomialOrderEvenNonpositive_M00027
import P.LaurentSeriesConditionPow_M98008
import P.WeightedSupportBound_M83480
import P.LogValuationPow_M84792
import P.AdjoinEqTopOfConsecutiveOrders_M12616

noncomputable section

open scoped LaurentSeries
open IsLocalRing

namespace w_arith.PolynomialLinearAlgebra_1.Genus_1.DerivationEmbeddingInvariance.ValuationFieldRestriction
open OppositeUnipotentFactorization

variable {L : Type} [Field L] (O : ValuationSubring L) {g : ℕ} (D : FixedPairDecomposition O g) (Y : ℕ → L⸨X⸩)
  (F : ℕ → MvPolynomial (Fin 2) L)

set_option maxHeartbeats 800000 in
theorem laurent_family_valuation_integrality (cells : CoreHypotheses) (valuation_restriction_2 : residue_approximation_by_base_field) (pow_dvd_of_mem_sup_span : ValuationIntegralityCriterion) (hg : 0 < g)
    (hs : IsUnit (small g : O)) (hD : D.theta_value_entry_nonvanishing)
    (hY : ∀ j ∈ Set.Icc (2 * g) (4 * g + 1), Y j ∈ (D.map O.subtype).ring ∧ laurent_series_condition j (Y j))
    (hF : ∀ j ∈ Set.Icc (2 * g) (4 * g),
      matrix_local_bound j (j + 1) (Y j) (Y (j + 1)) (F j) ∧ (∀ m, (F j).coeff m ∈ O) ∧
        ∀ m, m ≠ Finsupp.single 1 j → m ≠ Finsupp.single 0 (j + 1) → O.valuation ((F j).coeff m) < 1) :
    ∀ n, (Y (2 * g)).coeff n ∈ O := by
  classical
  set A := (D.map O.subtype).ring with hA
  obtain ⟨V, red, continuous_matrix_eq, hG⟩ := pow_dvd_of_mem_sup_span L (FractionRing A) O g D hD
  set ι : A →+* FractionRing A := algebraMap A (FractionRing A) with hι
  have is_unit_of_matrix_base_change : ∀ y ∈ D.ring, y.map O.subtype ∈ A := fun y hy =>
    ((cells.specializes_to_endomorphism_polynomial.core_identity_2 O g D hD).2.2.2.2.2.1 L O.subtype).2.2.2.1 y hy
  have intermediate_field_matrix_2 : ∀ c : L, algebraMap L L⸨X⸩ c = HahnSeries.C c := fun c => by
    simp [HahnSeries.algebraMap_apply']
  have torsion_points : ∀ c : O, algebraMap O O⸨X⸩ c = HahnSeries.C c := fun c => by
    simp [HahnSeries.algebraMap_apply']
  have hK2 : ∀ c : L, ι (algebraMap L A c) ∈ V → c ∈ O := by
    intro c hc
    have := ((hG (algebraMap L A c)).1.mp hc) 0
    change (algebraMap L L⸨X⸩ c).coeff 0 ∈ O at this
    rwa [intermediate_field_matrix_2, HahnSeries.C_apply, HahnSeries.coeff_single_same] at this
  have h_loc_10644 : ∀ c : O, ∃ h : V, (h : FractionRing A) = ι (algebraMap L A c) ∧ red h = HahnSeries.C (residue O c) := by
    intro c
    have hmem : HahnSeries.C c ∈ D.ring := torsion_points c ▸ D.ring.algebraMap_mem c
    obtain ⟨h, hh, hr⟩ := (hG (algebraMap L A c)).2.1 (HahnSeries.C c) hmem (by
      change (HahnSeries.C c).map O.subtype = algebraMap L L⸨X⸩ c
      rw [HahnSeries.map_C, intermediate_field_matrix_2]; rfl)
    exact ⟨h, hh, by rw [hr, HahnSeries.map_C]⟩
  have hK1 : ∀ c : L, O.valuation c < 1 → V.valuation (ι (algebraMap L A c)) < 1 := by
    intro c hc
    have h_mem_1318 : c ∈ O := (O.valuation_le_one_iff c).mp hc.le
    have hm : (⟨c, h_mem_1318⟩ : O) ∈ maximalIdeal O := (O.valuation_lt_one_iff ⟨c, h_mem_1318⟩).mpr hc
    obtain ⟨h, hh, hr⟩ := h_loc_10644 ⟨c, h_mem_1318⟩
    rw [(residue_eq_zero_iff _).mpr hm, map_zero] at hr
    rw [← hh]
    exact (continuous_matrix_eq h).mp hr
  have hM : ∀ y : A, ∀ n, (y : L⸨X⸩).coeff n = 1 → 1 ≤ V.valuation (ι y) := by
    intro y n hn
    have hy0 : y ≠ 0 := fun h => by simp [h] at hn
    obtain ⟨a, y₀, hy₀, hr0, hya⟩ := (hG y).2.2 hy0
    set h_loc_24971 : A := ⟨y₀.map O.subtype, is_unit_of_matrix_base_change y₀ hy₀⟩
    have hsplit : y = algebraMap L A a * h_loc_24971 := by
      apply Subtype.ext
      change (y : L⸨X⸩) = algebraMap L L⸨X⸩ a * y₀.map O.subtype
      rw [hya, intermediate_field_matrix_2, HahnSeries.C_mul_eq_smul]
    have height_cons_one_le_sum : V.valuation (ι h_loc_24971) = 1 := by
      have combine_arithmetic_bounds : ι h_loc_24971 ∈ V := (hG h_loc_24971).1.mpr fun m => by
        change (y₀.map O.subtype).coeff m ∈ O
        simp [HahnSeries.map_coeff]
      obtain ⟨h, hh, hr⟩ := (hG h_loc_24971).2.1 y₀ hy₀ rfl
      refine le_antisymm ((V.valuation_le_one_iff _).mpr combine_arithmetic_bounds) ?_
      rw [← hh]
      exact not_lt.mp fun hlt => hr0 (hr ▸ (continuous_matrix_eq h).mpr hlt)
    rw [hsplit, map_mul, map_mul, height_cons_one_le_sum, mul_one]
    by_contra hlt
    push Not at hlt
    have h_mem_745 : a ∈ O := hK2 a ((V.valuation_le_one_iff _).mp hlt.le)
    obtain ⟨h, hh, hr⟩ := h_loc_10644 ⟨a, h_mem_745⟩
    have hz : red h = 0 := (continuous_matrix_eq h).mpr (hh ▸ hlt)
    rw [hz] at hr
    have hres : residue O ⟨a, h_mem_745⟩ = 0 := by
      have := congrArg (fun x : (ResidueField O)⸨X⸩ => x.coeff 0) hr
      simpa using this.symm
    have hm : (⟨a, h_mem_745⟩ : O) ∈ maximalIdeal O := (residue_eq_zero_iff _).mp hres
    have h_loc_16179 : (⟨a, h_mem_745⟩ : O) * y₀.coeff n = 1 := by
      apply Subtype.ext
      have := hn
      rw [hya] at this
      simpa [HahnSeries.map_coeff] using this
    exact (mem_maximalIdeal _).mp hm ⟨⟨_, _, h_loc_16179, by rw [mul_comm]; exact h_loc_16179⟩, rfl⟩
  let h_loc_19129 : ℕ → A := fun j => if h : j ∈ Set.Icc (2 * g) (4 * g + 1) then ⟨Y j, (hY j h).1⟩ else 0
  have h_mem_956 : ∀ j ∈ Set.Icc (2 * g) (4 * g + 1), ((h_loc_19129 j : A) : L⸨X⸩) = Y j := fun j hj => by
    simp only [h_loc_19129]
    split_ifs
    rfl
  have has_independent_restrictions : ∀ j ∈ Set.Icc (2 * g) (4 * g + 1), 1 ≤ V.valuation (ι (h_loc_19129 j)) := fun j hj =>
    hM (h_loc_19129 j) (-(j : ℤ)) (by rw [h_mem_956 j hj]; exact (hY j hj).2.1)
  have com_102 : ∀ j ∈ Set.Icc (2 * g) (4 * g),
      V.valuation (ι (h_loc_19129 (j + 1))) ^ j = V.valuation (ι (h_loc_19129 j)) ^ (j + 1) := by
    intro j hj
    obtain ⟨h_ne_28, h_loc_6251⟩ := hj
    have hj0 : j ∈ Set.Icc (2 * g) (4 * g + 1) := ⟨h_ne_28, by omega⟩
    have hj1 : j + 1 ∈ Set.Icc (2 * g) (4 * g + 1) := ⟨by omega, by omega⟩
    obtain ⟨⟨hrel, hwt⟩, -, h_loc_18716⟩ := hF j ⟨h_ne_28, h_loc_6251⟩
    set φ : L →+* FractionRing A := ι.comp (algebraMap L A) with hφ
    set H : MvPolynomial (Fin 2) L := F j - MvPolynomial.X 1 ^ j + MvPolynomial.X 0 ^ (j + 1) with hH
    have h_ne_zero_861 : MvPolynomial.aeval ![h_loc_19129 j, h_loc_19129 (j + 1)] (F j) = 0 := by
      apply Subtype.ext
      have e := MvPolynomial.comp_aeval_apply ![h_loc_19129 j, h_loc_19129 (j + 1)] A.val (F j)
      rw [Subalgebra.coe_val] at e
      rw [e, ZeroMemClass.coe_zero]
      have h_loc_24996 : (fun i => ((![h_loc_19129 j, h_loc_19129 (j + 1)] i : A) : L⸨X⸩)) = ![Y j, Y (j + 1)] := by
        funext i
        fin_cases i
        · exact h_mem_956 j hj0
        · exact h_mem_956 (j + 1) hj1
      rw [h_loc_24996]
      exact hrel
    have hK0 : MvPolynomial.eval₂ φ ![ι (h_loc_19129 j), ι (h_loc_19129 (j + 1))] (F j) = 0 := by
      have e := MvPolynomial.eval₂_comp_left ι (algebraMap L A) ![h_loc_19129 j, h_loc_19129 (j + 1)] (F j)
      rw [← MvPolynomial.aeval_def, h_ne_zero_861, map_zero] at e
      have h_loc_18174 : (⇑ι ∘ ![h_loc_19129 j, h_loc_19129 (j + 1)]) = ![ι (h_loc_19129 j), ι (h_loc_19129 (j + 1))] := by
        funext i
        fin_cases i <;> rfl
      rw [h_loc_18174] at e
      exact e.symm
    refine ThetaValuation.valuation_balance_of_weighted_relation V.valuation (by omega) (by omega) (ι (h_loc_19129 j)) (ι (h_loc_19129 (j + 1)))
      (has_independent_restrictions j hj0) (has_independent_restrictions (j + 1) hj1) (H.map φ) (fun m hm => ?_) ?_
    · have hm' : m ∈ H.support := MvPolynomial.support_map_subset φ H hm
      have hw := hwt m hm'
      have h1 : m ≠ Finsupp.single 1 j := by
        rintro rfl; simp at hw
      have h2 : m ≠ Finsupp.single 0 (j + 1) := by
        rintro rfl; simp at hw; linarith
      refine ⟨hw, ?_⟩
      have hc : H.coeff m = (F j).coeff m := by
        have h2' : ¬(Finsupp.single 0 j + Finsupp.single 0 1 = m) := by
          rw [← Finsupp.single_add]; exact Ne.symm h2
        simp [hH, MvPolynomial.coeff_X_pow, Ne.symm h1, h2']
      rw [MvPolynomial.coeff_map, hc]
      exact hK1 _ (h_loc_18716 m h1 h2)
    · rw [MvPolynomial.eval_map, hH]
      simp only [MvPolynomial.eval₂_add, MvPolynomial.eval₂_sub, MvPolynomial.eval₂_pow, MvPolynomial.eval₂_X, hK0]
      simp
  by_contra hnot
  have h2g : 2 * g ∈ Set.Icc (2 * g) (4 * g + 1) := ⟨le_rfl, by omega⟩
  have h_mem_1141 : 2 * g + 1 ∈ Set.Icc (2 * g) (4 * g + 1) := ⟨by omega, by omega⟩
  have hLK : ∀ c : L, algebraMap L (FractionRing A) c = ι (algebraMap L A c) := fun c =>
    IsScalarTower.algebraMap_apply L A (FractionRing A) c
  have h_lt_1239 : 1 < V.valuation (ι (h_loc_19129 (2 * g))) := by
    by_contra hle
    push Not at hle
    refine hnot fun n => ?_
    have := (hG _).1.mp ((V.valuation_le_one_iff _).mp hle) n
    rwa [h_mem_956 _ h2g] at this
  have h_loc_20518 : V.valuation (ι (h_loc_19129 (2 * g + 1))) ^ (2 * g) = V.valuation (ι (h_loc_19129 (2 * g))) ^ (2 * g + 1) :=
    com_102 (2 * g) ⟨le_rfl, by omega⟩
  obtain ⟨G, h_le_3485, h_loc_14617⟩ : ∃ G : MvPolynomial (Fin 2) L, (∀ m ∈ G.support,
      m 0 * (2 * g) + m 1 * (2 * g + 1) < 2 * g * (2 * g + 1) ∧
        V.valuation (algebraMap L (FractionRing A) (G.coeff m)) < 1) ∧
      ι (h_loc_19129 (2 * g + 1)) ^ (2 * g) - ι (h_loc_19129 (2 * g)) ^ (2 * g + 1) +
        MvPolynomial.eval ![ι (h_loc_19129 (2 * g)), ι (h_loc_19129 (2 * g + 1))] (G.map (algebraMap L (FractionRing A))) = 0 := by
    obtain ⟨⟨hrel, hwt⟩, -, h_loc_18716⟩ := hF (2 * g) ⟨le_rfl, by omega⟩
    refine ⟨F (2 * g) - MvPolynomial.X 1 ^ (2 * g) + MvPolynomial.X 0 ^ (2 * g + 1), fun m hm => ?_, ?_⟩
    · have hw := hwt m hm
      have h1 : m ≠ Finsupp.single 1 (2 * g) := by
        rintro rfl; simp at hw
      have h2 : m ≠ Finsupp.single 0 (2 * g + 1) := by
        rintro rfl; simp at hw; linarith
      refine ⟨hw, ?_⟩
      have hc : (F (2 * g) - MvPolynomial.X 1 ^ (2 * g) + MvPolynomial.X 0 ^ (2 * g + 1)).coeff m =
          (F (2 * g)).coeff m := by
        rw [MvPolynomial.coeff_add, MvPolynomial.coeff_sub, MvPolynomial.coeff_X_pow, MvPolynomial.coeff_X_pow,
          if_neg (Ne.symm h1), if_neg (Ne.symm h2), sub_zero, add_zero]
      rw [hc, hLK]
      exact hK1 _ (h_loc_18716 m h1 h2)
    · have h_ne_zero_861 : MvPolynomial.aeval ![h_loc_19129 (2 * g), h_loc_19129 (2 * g + 1)] (F (2 * g)) = 0 := by
        apply Subtype.ext
        have e := MvPolynomial.comp_aeval_apply ![h_loc_19129 (2 * g), h_loc_19129 (2 * g + 1)] A.val (F (2 * g))
        rw [Subalgebra.coe_val] at e
        rw [e, ZeroMemClass.coe_zero]
        have h_loc_24996 : (fun i => ((![h_loc_19129 (2 * g), h_loc_19129 (2 * g + 1)] i : A) : L⸨X⸩)) = ![Y (2 * g), Y (2 * g + 1)] := by
          funext i
          fin_cases i
          · exact h_mem_956 _ h2g
          · exact h_mem_956 _ h_mem_1141
        rw [h_loc_24996]
        exact hrel
      have hK0 : MvPolynomial.eval₂ (algebraMap L (FractionRing A)) ![ι (h_loc_19129 (2 * g)), ι (h_loc_19129 (2 * g + 1))]
          (F (2 * g)) = 0 := by
        have e := MvPolynomial.eval₂_comp_left ι (algebraMap L A) ![h_loc_19129 (2 * g), h_loc_19129 (2 * g + 1)] (F (2 * g))
        rw [← MvPolynomial.aeval_def, h_ne_zero_861, map_zero] at e
        have h_loc_18174 : (⇑ι ∘ ![h_loc_19129 (2 * g), h_loc_19129 (2 * g + 1)]) = ![ι (h_loc_19129 (2 * g)), ι (h_loc_19129 (2 * g + 1))] := by
          funext i
          fin_cases i <;> rfl
        rw [h_loc_18174, ← IsScalarTower.algebraMap_eq] at e
        exact e.symm
      rw [MvPolynomial.eval_map]
      simp only [MvPolynomial.eval₂_add, MvPolynomial.eval₂_sub, MvPolynomial.eval₂_pow, MvPolynomial.eval₂_X, hK0]
      simp
  obtain ⟨w, hw0, hwv, hwz⟩ : ∃ w : L, w ≠ 0 ∧
      V.valuation (algebraMap L (FractionRing A) w) = V.valuation (ι (h_loc_19129 (2 * g + 1))) ∧
      V.valuation (ι (h_loc_19129 (2 * g + 1)) / algebraMap L (FractionRing A) w - 1) < 1 := by
    have eva_108 : ∀ j ∈ Set.Icc (2 * g) (4 * g + 1), h_loc_19129 j ≠ 0 := fun j hj h => by
      have e := (hY j hj).2.1
      rw [← h_mem_956 j hj, h] at e
      simp at e
    have hv1 : ∀ u : V, red u ≠ 0 → V.valuation (u : FractionRing A) = 1 := fun u hu =>
      le_antisymm ((V.valuation_le_one_iff _).mpr u.2) (not_lt.mp fun hlt => hu ((continuous_matrix_eq u).mpr hlt))
    have hsplit : ∀ (s : A) (a : L) (W : O⸨X⸩) (hW : W ∈ D.ring), (s : L⸨X⸩) = a • W.map O.subtype →
        s = algebraMap L A a * ⟨_, is_unit_of_matrix_base_change W hW⟩ := fun s a W hW h => Subtype.ext (by
      change (s : L⸨X⸩) = algebraMap L L⸨X⸩ a * W.map O.subtype
      rw [h, intermediate_field_matrix_2, HahnSeries.C_mul_eq_smul])
    obtain ⟨a, Y₀, h_mem_2286, h_arg_10034, hya⟩ := (hG _).2.2 (eva_108 _ h2g)
    obtain ⟨b, Z₀, h_le_8020, h_arg_5823, hzb⟩ := (hG _).2.2 (eva_108 _ h_mem_1141)
    obtain ⟨integer_constraint_entry, hyh, hyr⟩ := (hG ⟨_, is_unit_of_matrix_base_change _ h_mem_2286⟩).2.1 Y₀ h_mem_2286 rfl
    obtain ⟨mixed_monomial_coordinate, h_loc_9044, hzr⟩ := (hG ⟨_, is_unit_of_matrix_base_change _ h_le_8020⟩).2.1 Z₀ h_le_8020 rfl
    have h_loc_10352 : V.valuation (integer_constraint_entry : FractionRing A) = 1 := hv1 integer_constraint_entry (by rw [hyr]; exact h_arg_10034)
    have h_loc_10940 : V.valuation (mixed_monomial_coordinate : FractionRing A) = 1 := hv1 mixed_monomial_coordinate (by rw [hzr]; exact h_arg_5823)
    have uniform_points_of_torsion_orbit_sum : ι (h_loc_19129 (2 * g)) = algebraMap L (FractionRing A) a * integer_constraint_entry := by
      rw [hsplit _ a Y₀ h_mem_2286 hya, map_mul, hLK, hyh]
    have hzs : ι (h_loc_19129 (2 * g + 1)) = algebraMap L (FractionRing A) b * mixed_monomial_coordinate := by
      rw [hsplit _ b Z₀ h_le_8020 hzb, map_mul, hLK, h_loc_9044]
    have hva : V.valuation (ι (h_loc_19129 (2 * g))) = V.valuation (algebraMap L (FractionRing A) a) := by
      rw [uniform_points_of_torsion_orbit_sum, map_mul, h_loc_10352, mul_one]
    have hvb : V.valuation (ι (h_loc_19129 (2 * g + 1))) = V.valuation (algebraMap L (FractionRing A) b) := by
      rw [hzs, map_mul, h_loc_10940, mul_one]
    have h_lt_671 : 1 < V.valuation (algebraMap L (FractionRing A) a) := hva ▸ h_lt_1239
    have ha0 : a ≠ 0 := by
      rintro rfl
      simp at h_lt_671
    have h_lt_791 : V.valuation (ι (h_loc_19129 (2 * g))) ^ (2 * g + 1) ≠ 0 :=
      pow_ne_zero _ (ne_of_gt (lt_trans zero_lt_one h_lt_1239))
    have hE : V.valuation (MvPolynomial.eval ![ι (h_loc_19129 (2 * g)), ι (h_loc_19129 (2 * g + 1))]
        (G.map (algebraMap L (FractionRing A)))) < V.valuation (ι (h_loc_19129 (2 * g))) ^ (2 * g + 1) := by
      rw [MvPolynomial.eval_eq']
      refine Valuation.map_sum_lt _ h_lt_791 fun m hm => ?_
      have hm' : m ∈ G.support := MvPolynomial.support_map_subset _ G hm
      obtain ⟨hw, hc⟩ := h_le_3485 m hm'
      rw [Fin.prod_univ_two, MvPolynomial.coeff_map, map_mul, map_mul, map_pow, map_pow]
      have hle : V.valuation (ι (h_loc_19129 (2 * g))) ^ m 0 * V.valuation (ι (h_loc_19129 (2 * g + 1))) ^ m 1 ≤
          V.valuation (ι (h_loc_19129 (2 * g))) ^ (2 * g + 1) := by
        refine (pow_le_pow_iff_left₀ zero_le zero_le (by omega : 2 * g ≠ 0)).mp ?_
        calc (V.valuation (ι (h_loc_19129 (2 * g))) ^ m 0 * V.valuation (ι (h_loc_19129 (2 * g + 1))) ^ m 1) ^ (2 * g)
            = V.valuation (ι (h_loc_19129 (2 * g))) ^ (m 0 * (2 * g)) *
                (V.valuation (ι (h_loc_19129 (2 * g + 1))) ^ (2 * g)) ^ m 1 := by
              rw [mul_pow, ← pow_mul, ← pow_mul, ← pow_mul, mul_comm (m 1)]
          _ = V.valuation (ι (h_loc_19129 (2 * g))) ^ (m 0 * (2 * g) + m 1 * (2 * g + 1)) := by
              rw [h_loc_20518, ← pow_mul, ← pow_add, mul_comm (2 * g + 1)]
          _ ≤ V.valuation (ι (h_loc_19129 (2 * g))) ^ (2 * g * (2 * g + 1)) := pow_le_pow_right' h_lt_1239.le hw.le
          _ = (V.valuation (ι (h_loc_19129 (2 * g))) ^ (2 * g + 1)) ^ (2 * g) := by
              rw [← pow_mul, Nat.mul_comm (2 * g + 1) (2 * g)]
      calc V.valuation (algebraMap L (FractionRing A) (G.coeff m)) *
            (V.valuation (ι (h_loc_19129 (2 * g))) ^ m 0 * V.valuation (ι (h_loc_19129 (2 * g + 1))) ^ m 1)
          ≤ V.valuation (algebraMap L (FractionRing A) (G.coeff m)) *
            V.valuation (ι (h_loc_19129 (2 * g))) ^ (2 * g + 1) := by gcongr
        _ < 1 * V.valuation (ι (h_loc_19129 (2 * g))) ^ (2 * g + 1) :=
            mul_lt_mul_of_pos_right hc (zero_lt_iff.mpr h_lt_791)
        _ = _ := one_mul _
    set α := algebraMap L (FractionRing A) a with hα
    set β := algebraMap L (FractionRing A) b with hβ
    have hα0 : α ≠ 0 := by rw [hα]; exact (map_ne_zero _).mpr ha0
    set c : L := b ^ (2 * g) / a ^ (2 * g + 1) with h_arg_12545
    have hγ : algebraMap L (FractionRing A) c = β ^ (2 * g) / α ^ (2 * g + 1) := by
      rw [h_arg_12545, map_div₀, map_pow, map_pow]
    have h_loc_24283 : V.valuation (algebraMap L (FractionRing A) c) = 1 := by
      rw [hγ, map_div₀, map_pow, map_pow, ← hvb, ← hva, h_loc_20518, div_self h_lt_791]
    have h_mem_1318 : c ∈ O := hK2 c (by rw [← hLK]; exact (V.valuation_le_one_iff _).mp h_loc_24283.le)
    obtain ⟨h_loc_10659, h_arg_2274, h_loc_16019⟩ := h_loc_10644 ⟨c, h_mem_1318⟩
    have hres : residue O ⟨c, h_mem_1318⟩ ≠ 0 := by
      intro h0
      rw [h0, map_zero] at h_loc_16019
      have := (continuous_matrix_eq h_loc_10659).mp h_loc_16019
      rw [h_arg_2274, ← hLK, h_loc_24283] at this
      exact lt_irrefl _ this
    set ε := MvPolynomial.eval ![ι (h_loc_19129 (2 * g)), ι (h_loc_19129 (2 * g + 1))]
        (G.map (algebraMap L (FractionRing A))) / α ^ (2 * g + 1) with h_arg_3884
    have h_lt_363 : V.valuation ε < 1 := by
      rw [h_arg_3884, map_div₀, map_pow, ← hva]
      exact (div_lt_one₀ (zero_lt_iff.mpr h_lt_791)).mpr hE
    have h_mem_244 : ε ∈ V := (V.valuation_le_one_iff _).mp h_lt_363.le
    have h_loc_12812 : (h_loc_10659 : FractionRing A) * (mixed_monomial_coordinate : FractionRing A) ^ (2 * g) - (integer_constraint_entry : FractionRing A) ^ (2 * g + 1) + ε = 0 := by
      rw [h_arg_2274, ← hLK, hγ, h_arg_3884]
      have h : (β * mixed_monomial_coordinate) ^ (2 * g) - (α * integer_constraint_entry) ^ (2 * g + 1) + MvPolynomial.eval ![ι (h_loc_19129 (2 * g)), ι (h_loc_19129 (2 * g + 1))]
          (G.map (algebraMap L (FractionRing A))) = 0 := by
        rw [hα, hβ, ← uniform_points_of_torsion_orbit_sum, ← hzs]; exact h_loc_14617
      have e : β ^ (2 * g) / α ^ (2 * g + 1) * (mixed_monomial_coordinate : FractionRing A) ^ (2 * g) - (integer_constraint_entry : FractionRing A) ^ (2 * g + 1) +
          MvPolynomial.eval ![ι (h_loc_19129 (2 * g)), ι (h_loc_19129 (2 * g + 1))] (G.map (algebraMap L (FractionRing A))) /
            α ^ (2 * g + 1) = ((β * mixed_monomial_coordinate) ^ (2 * g) - (α * integer_constraint_entry) ^ (2 * g + 1) + MvPolynomial.eval
              ![ι (h_loc_19129 (2 * g)), ι (h_loc_19129 (2 * g + 1))] (G.map (algebraMap L (FractionRing A)))) / α ^ (2 * g + 1) := by
        field_simp
        ring
      rw [e, h, zero_div]
    obtain ⟨h_arg_7086, h_arg_1191⟩ : ∃ e : V, (e : FractionRing A) = ε := ⟨⟨ε, h_mem_244⟩, rfl⟩
    have h_loc_6844 : h_loc_10659 * mixed_monomial_coordinate ^ (2 * g) - integer_constraint_entry ^ (2 * g + 1) + h_arg_7086 = 0 := by
      apply Subtype.ext
      rw [← h_arg_1191] at h_loc_12812
      exact h_loc_12812
    have h_loc_17163 : red h_arg_7086 = 0 := (continuous_matrix_eq _).mpr (by rw [h_arg_1191]; exact h_lt_363)
    have heqR := congrArg red h_loc_6844
    rw [red.map_add, red.map_sub, red.map_mul, red.map_pow, red.map_pow, h_loc_17163, h_loc_16019, hyr, hzr, add_zero,
      red.map_zero, sub_eq_zero] at heqR
    have h_loc_21020 : (D.map (residue O)).theta_value_entry_nonvanishing :=
      ((cells.specializes_to_endomorphism_polynomial.core_identity_2 O g D hD).2.2.2.2.2.1 _ (residue O)).1
    have hB : ∀ x ∈ (D.map (residue O)).ring, (∀ n : ℤ, n ≤ 0 → x.coeff n = 0) → x = 0 := by
      intro x hx hx0
      rw [((cells.specializes_to_endomorphism_polynomial.core_identity_2 _ g _ h_loc_21020).1 x).mp hx]
      apply finsum_eq_zero_of_forall_eq_zero
      intro l
      rw [hx0 _ (by omega), zero_smul]
    have h_loc_3608 : ∀ W ∈ D.ring, W.map (residue O) ∈ (D.map (residue O)).ring := fun W hW =>
      ((cells.specializes_to_endomorphism_polynomial.core_identity_2 O g D hD).2.2.2.2.2.1 _ (residue O)).2.2.2.1 W hW
    have h_loc_5793 : -((2 * g : ℕ) : ℤ) < (Y₀.map (residue O)).order := by
      by_contra hle
      push Not at hle
      apply (HahnSeries.coeff_order_eq_zero.not.mpr h_arg_10034)
      have h_loc_16179 : ∀ n : ℤ, a * (Y₀.coeff n : L) = (Y (2 * g)).coeff n := fun n => by
        have := congrArg (fun s : L⸨X⸩ => s.coeff n) hya
        simp only [HahnSeries.coeff_smul, HahnSeries.map_coeff, smul_eq_mul] at this
        rw [← h_mem_956 _ h2g]; exact this.symm
      set n := (Y₀.map (residue O)).order
      rw [HahnSeries.map_coeff]
      rcases lt_or_eq_of_le hle with hlt | heq
      · have h0 := (hY _ h2g).2.2 n (by exact_mod_cast hlt)
        rw [← h_loc_16179 n, mul_eq_zero] at h0
        have : Y₀.coeff n = 0 := Subtype.ext (h0.resolve_left ha0)
        rw [this, map_zero]
      · have h1 := (hY _ h2g).2.1
        rw [← heq] at h1
        rw [← h_loc_16179] at h1
        have h_loc_13118 : (Y₀.coeff n : L) = a⁻¹ := by
          field_simp
          rw [mul_comm]; exact h1
        obtain ⟨hn, h_loc_6109, hnr⟩ := h_loc_10644 (Y₀.coeff n)
        have h_lt_299 : V.valuation (hn : FractionRing A) < 1 := by
          rw [h_loc_6109, ← hLK, h_loc_13118, map_inv₀, map_inv₀]
          exact inv_lt_one_of_one_lt₀ h_lt_671
        have := (continuous_matrix_eq hn).mpr h_lt_299
        rw [hnr] at this
        have := congrArg (fun s : (ResidueField O)⸨X⸩ => s.coeff 0) this
        simpa using this
    obtain ⟨t, exc_101, h_loc_6922⟩ := FieldArithmetic.laurent_order_comparison_of_principal_parts hg _ hB _ _ (h_loc_3608 Y₀ h_mem_2286) (h_loc_3608 Z₀ h_le_8020)
      h_arg_10034 h_arg_5823 h_loc_5793 _ hres heqR.symm
    obtain ⟨t', ht'⟩ := IsLocalRing.residue_surjective t
    obtain ⟨h_arg_13021, h_arg_9225, h_loc_17938⟩ := h_loc_10644 t'
    have hτ1 : V.valuation (h_arg_13021 : FractionRing A) = 1 := hv1 h_arg_13021 (by
      rw [h_loc_17938, ht']; exact fun h => exc_101 (by simpa using congrArg (fun s : (ResidueField O)⸨X⸩ => s.coeff 0) h))
    have h_le_4907 : (h_arg_13021 : FractionRing A) ≠ 0 := fun h => by rw [h, map_zero] at hτ1; exact zero_ne_one hτ1
    have h_ne_zero_1056 : β ≠ 0 := fun h => by
      have := lt_of_lt_of_le zero_lt_one (has_independent_restrictions _ h_mem_1141)
      rw [hvb, h, map_zero] at this
      exact lt_irrefl _ this
    refine ⟨b * t', ?_, ?_, ?_⟩
    · have analytic_polynomial_condition_of_special_linear : b ≠ 0 := fun h => h_ne_zero_1056 (by rw [hβ, h, map_zero])
      have h_ne_zero_978 : (t' : L) ≠ 0 := fun h => h_le_4907 (by rw [h_arg_9225, ← hLK, h, map_zero])
      exact mul_ne_zero analytic_polynomial_condition_of_special_linear h_ne_zero_978
    · rw [map_mul, map_mul, ← hβ, ← hvb, hLK t', ← h_arg_9225, hτ1, mul_one]
    · have h_loc_16509 : ι (h_loc_19129 (2 * g + 1)) / algebraMap L (FractionRing A) (b * t') - 1 =
          ((mixed_monomial_coordinate : FractionRing A) - h_arg_13021) / h_arg_13021 := by
        rw [hzs, map_mul, hLK t', ← h_arg_9225, ← hβ]
        field_simp
      rw [h_loc_16509, map_div₀, hτ1, div_one]
      have hd : red (mixed_monomial_coordinate - h_arg_13021) = 0 := by
        rw [red.map_sub, hzr, h_loc_17938, h_loc_6922, ht', sub_self]
      have := (continuous_matrix_eq _).mp hd
      exact this
  have h_loc_20459 : V.valuation ((2 * g : ℕ) : FractionRing A) = 1 := by
    have hdvd : 2 * g ∣ small g := Nat.dvd_factorial (by omega)
      (le_trans (by omega : 2 * g ≤ 4 * g + 2) (Nat.le_self_pow (by norm_num) _))
    have hu : IsUnit ((2 * g : ℕ) : O) := isUnit_of_dvd_unit (Nat.cast_dvd_cast hdvd) hs
    obtain ⟨u, hu'⟩ := hu
    have h_mem_705 : ∀ c : O, algebraMap L (FractionRing A) c ∈ V := fun c =>
      hLK c ▸ (hG _).1.mpr fun n => by
        change (algebraMap L L⸨X⸩ c).coeff n ∈ O
        rw [intermediate_field_matrix_2, HahnSeries.C_apply, HahnSeries.coeff_single]
        split_ifs
        · exact c.2
        · exact O.zero_mem
    have e1 : ((2 * g : ℕ) : FractionRing A) = algebraMap L (FractionRing A) ((u : O) : L) := by
      rw [hu', SubringClass.coe_natCast, map_natCast]
    have h1 := (V.valuation_le_one_iff _).mpr (h_mem_705 u)
    have h2 := (V.valuation_le_one_iff _).mpr (h_mem_705 (u⁻¹ : Oˣ))
    have height_bound_prod : V.valuation (algebraMap L (FractionRing A) ((u : O) : L)) *
        V.valuation (algebraMap L (FractionRing A) (((u⁻¹ : Oˣ) : O) : L)) = 1 := by
      rw [← map_mul, ← map_mul]
      have : ((u : O) : L) * (((u⁻¹ : Oˣ) : O) : L) = 1 := by
        rw [← MulMemClass.coe_mul]; simp
      simp [this]
    rw [e1]
    exact le_antisymm h1 (by
      by_contra hlt
      push Not at hlt
      have := mul_lt_one_of_lt_of_le hlt h2
      rw [height_bound_prod] at this
      exact lt_irrefl _ this)
  have htop : IntermediateField.adjoin L {ι (h_loc_19129 (2 * g)), ι (h_loc_19129 (2 * g + 1))} = ⊤ :=
    PolynomialFieldExtension_1.adjoin_eq_top_of_consecutive_orders cells hg (D.map O.subtype)
      ((cells.specializes_to_endomorphism_polynomial.core_identity_2 O g D hD).2.2.2.2.2.1 _ O.subtype).1 (h_loc_19129 (2 * g)) (h_loc_19129 (2 * g + 1))
      (by rw [h_mem_956 _ h2g]; exact (hY _ h2g).2) (by rw [h_mem_956 _ h_mem_1141]; exact (hY _ h_mem_1141).2)
  have h_loc_8553 := ValuationCompositum.weighted_support_bound valuation_restriction_2 V hg _ _ w hw0 G h_le_3485 h_loc_14617
    (has_independent_restrictions _ h2g) (by rw [hwv, h_loc_20518]) hwz h_loc_20459 htop
  obtain ⟨z₀, hyz, h_mem_1337, h_loc_13507⟩ : ∃ z₀ : V, ι (h_loc_19129 (2 * g)) ∈ IntermediateField.adjoin L {(z₀ : FractionRing A)} ∧
      red z₀ ∈ (D.map (residue O)).ring ∧ (red z₀).order < 0 := by
    set c₀ := (Y (2 * g)).coeff 0
    set x : A := h_loc_19129 (2 * g) - algebraMap L A c₀ with h_arg_1444
    have hxval : (x : L⸨X⸩) = Y (2 * g) - HahnSeries.C c₀ := by
      rw [h_arg_1444, Subalgebra.coe_sub, h_mem_956 _ h2g]
      rw [← intermediate_field_matrix_2]; rfl
    have hx0 : x ≠ 0 := by
      intro hx
      have e := congrArg (fun s : A => (s : L⸨X⸩).coeff (-((2 * g : ℕ) : ℤ))) hx
      simp only [hxval, ZeroMemClass.coe_zero, HahnSeries.coeff_zero, HahnSeries.coeff_sub, HahnSeries.C_apply,
        HahnSeries.coeff_single] at e
      rw [(hY _ h2g).2.1, if_neg (by omega)] at e
      simp at e
    obtain ⟨a₁, W₀, h_loc_19809, hWr, hxa⟩ := (hG x).2.2 hx0
    obtain ⟨h, hh, hr⟩ := (hG ⟨_, is_unit_of_matrix_base_change _ h_loc_19809⟩).2.1 W₀ h_loc_19809 rfl
    refine ⟨h, ?_, ?_, ?_⟩
    · have hsplit : h_loc_19129 (2 * g) = algebraMap L A a₁ * ⟨_, is_unit_of_matrix_base_change _ h_loc_19809⟩ + algebraMap L A c₀ := by
        rw [← sub_eq_iff_eq_add, ← h_arg_1444]
        apply Subtype.ext
        change (x : L⸨X⸩) = algebraMap L L⸨X⸩ a₁ * W₀.map O.subtype
        rw [hxa, intermediate_field_matrix_2, HahnSeries.C_mul_eq_smul]
      rw [hsplit, map_add, map_mul, ← hLK, ← hLK, ← hh]
      exact add_mem (mul_mem (IntermediateField.algebraMap_mem _ _)
        (IntermediateField.mem_adjoin_simple_self L _)) (IntermediateField.algebraMap_mem _ _)
    · rw [hr]
      exact ((cells.specializes_to_endomorphism_polynomial.core_identity_2 O g D hD).2.2.2.2.2.1 _ (residue O)).2.2.2.1 W₀ h_loc_19809
    · rw [hr]
      have h_loc_21020 : (D.map (residue O)).theta_value_entry_nonvanishing :=
        ((cells.specializes_to_endomorphism_polynomial.core_identity_2 O g D hD).2.2.2.2.2.1 _ (residue O)).1
      have h_loc_13594 : W₀.map (residue O) ∈ (D.map (residue O)).ring :=
        ((cells.specializes_to_endomorphism_polynomial.core_identity_2 O g D hD).2.2.2.2.2.1 _ (residue O)).2.2.2.1 W₀ h_loc_19809
      have parabolic_lie_automorphism_exp_of_nilpotent_ad := ((cells.specializes_to_endomorphism_polynomial.core_identity_2 _ g _ h_loc_21020).1 _).mp h_loc_13594
      have hc0 : (W₀.map (residue O)).coeff 0 = 0 := by
        have e : (x : L⸨X⸩).coeff 0 = 0 := by
          rw [hxval, HahnSeries.coeff_sub, HahnSeries.C_apply, HahnSeries.coeff_single_same]
          exact sub_self _
        rw [hxa] at e
        have ha₁ : a₁ ≠ 0 := by
          rintro rfl
          exact hx0 (Subtype.ext (by rw [hxa, zero_smul]; rfl))
        simp only [HahnSeries.coeff_smul, HahnSeries.map_coeff, smul_eq_mul, mul_eq_zero, ha₁, false_or] at e
        simp only [HahnSeries.map_coeff]
        have : W₀.coeff 0 = 0 := Subtype.ext e
        rw [this, map_zero]
      by_contra h_loc_9144
      push Not at h_loc_9144
      apply hWr
      rw [parabolic_lie_automorphism_exp_of_nilpotent_ad]
      apply finsum_eq_zero_of_forall_eq_zero
      intro l
      rcases Nat.eq_zero_or_pos l with rfl | hl
      · rw [Nat.cast_zero, neg_zero, hc0, zero_smul]
      · have : (W₀.map (residue O)).coeff (-(l : ℤ)) = 0 :=
          HahnSeries.coeff_eq_zero_of_lt_order (lt_of_lt_of_le (by omega) h_loc_9144)
        rw [this, zero_smul]
  have hO : ∀ c : L, algebraMap L (FractionRing A) c ∈ V ↔ c ∈ O := by
    intro c
    rw [hLK]
    refine ⟨hK2 c, fun hc => (hG _).1.mpr fun n => ?_⟩
    change (algebraMap L L⸨X⸩ c).coeff n ∈ O
    rw [intermediate_field_matrix_2, HahnSeries.C_apply, HahnSeries.coeff_single]
    split_ifs
    · exact hc
    · exact O.zero_mem
  have hρ : ∀ c : O, ∃ h : V, (h : FractionRing A) = algebraMap L (FractionRing A) c ∧
      red h = HahnSeries.C (residue O c) := by
    intro c
    obtain ⟨h, hh, hr⟩ := h_loc_10644 c
    exact ⟨h, by rw [hh, hLK], hr⟩
  have h_loc_12721 := ValuationCompatibility.exists_separable_polynomial_relation O V red (residue O) continuous_matrix_eq hO hρ z₀ h_loc_13507
  have h_loc_7991 : ∀ j ∈ Set.Icc (2 * g) (4 * g + 1), ∃ P Q : Polynomial (ResidueField O), Q ≠ 0 ∧
      (D.map (residue O)).f j * Polynomial.aeval (red z₀) Q = Polynomial.aeval (red z₀) P := by
    intro j _
    have hmem : D.f j ∈ D.ring := Algebra.subset_adjoin ⟨j, rfl⟩
    obtain ⟨h, hh, hr⟩ := (hG ⟨_, is_unit_of_matrix_base_change _ hmem⟩).2.1 (D.f j) hmem rfl
    obtain ⟨q, hq, hqv⟩ := h_loc_8553 h h.2
    have hqV : q ∈ V := by
      have hd : (h : FractionRing A) - q ∈ V := (V.valuation_le_one_iff _).mp hqv.le
      have := V.sub_mem h.2 hd
      rwa [sub_sub_cancel] at this
    have hq' : q ∈ IntermediateField.adjoin L {(z₀ : FractionRing A)} :=
      (IntermediateField.adjoin_simple_le_iff.mpr hyz) hq
    obtain ⟨P, Q, hQ, hPQ⟩ := h_loc_12721 q hq' hqV
    refine ⟨P, Q, hQ, ?_⟩
    have hdiff : red (h - ⟨q, hqV⟩) = 0 := by
      rw [continuous_matrix_eq]
      exact hqv
    have e := red.map_sub h ⟨q, hqV⟩
    rw [hdiff] at e
    have h_loc_9673 : red h = red ⟨q, hqV⟩ := sub_eq_zero.mp e.symm
    rw [← hPQ, ← h_loc_9673, hr]
    rfl
  obtain ⟨scaled_corrections_mem_valuation_subring, has_maximal_galois_displacement, h_loc_3705, h1⟩ := h_loc_7991 (2 * g) h2g
  obtain ⟨BinaryPolynomial_1, weighted_value_condition, h_le_3344, h2⟩ := h_loc_7991 (2 * g + 1) h_mem_1141
  have h_loc_21020 : (D.map (residue O)).theta_value_entry_nonvanishing :=
    ((cells.specializes_to_endomorphism_polynomial.core_identity_2 O g D hD).2.2.2.2.2.1 _ (residue O)).1
  have h_monic_17 := (cells.specializes_to_endomorphism_polynomial.core_identity_2 _ g _ h_loc_21020).2.1
  have hm1 := LaurentSeriesSupport.laurent_condition_iff.mp (h_monic_17 (2 * g) le_rfl)
  have par_101 := LaurentSeriesSupport.laurent_condition_iff.mp (h_monic_17 (2 * g + 1) (by omega))
  have h_loc_11985 := ((cells.specializes_to_endomorphism_polynomial.polynomial_linear_independence (ResidueField O) g (D.map (residue O)).ring).2
    (D.map (residue O)) h_loc_21020 rfl).2.1
  exact ThetaSeriesRelations.laurent_order_comparison hg _ h_loc_11985 (red z₀) h_mem_1337 h_loc_13507 _ _ hm1.1 par_101.1 hm1.2.1 par_101.2.1
    ⟨scaled_corrections_mem_valuation_subring, has_maximal_galois_displacement, h_loc_3705, h1⟩ ⟨BinaryPolynomial_1, weighted_value_condition, h_le_3344, h2⟩

theorem laurent_family_integrality_of_core_hypotheses (cells : CoreHypotheses) (valuation_restriction_2 : residue_approximation_by_base_field) (pow_dvd_of_mem_sup_span : ValuationIntegralityCriterion) (hg : 0 < g)
    (hs : IsUnit (small g : O)) (hD : D.theta_value_entry_nonvanishing)
    (hY : ∀ j ∈ Set.Icc (2 * g) (4 * g + 1), Y j ∈ (D.map O.subtype).ring ∧ laurent_series_condition j (Y j))
    (hF : ∀ j ∈ Set.Icc (2 * g) (4 * g),
      matrix_local_bound j (j + 1) (Y j) (Y (j + 1)) (F j) ∧ (∀ m, (F j).coeff m ∈ O) ∧
        ∀ m, m ≠ Finsupp.single 1 j → m ≠ Finsupp.single 0 (j + 1) → O.valuation ((F j).coeff m) < 1) :
    ∀ j ∈ Set.Icc (2 * g) (4 * g + 1), ∀ n, (Y j).coeff n ∈ O :=
  MvPolynomialValuation.local_matrix_bound_iteration O D Y F cells pow_dvd_of_mem_sup_span hg hD hY hF
    (laurent_family_valuation_integrality O D Y F cells valuation_restriction_2 pow_dvd_of_mem_sup_span hg hs hD hY hF)

end w_arith.PolynomialLinearAlgebra_1.Genus_1.DerivationEmbeddingInvariance.ValuationFieldRestriction
