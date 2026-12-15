import P.ModelLiftingPrinciples_M31198
import P.PowLePowOfOneLe_M97362

noncomputable section

open scoped LaurentSeries
open IsLocalRing

namespace w_arith.PolynomialLinearAlgebra_1.Genus_1.DerivationEmbeddingInvariance.MvPolynomialValuation
open OppositeUnipotentFactorization

variable {L : Type} [Field L] (O : ValuationSubring L) {g : ℕ} (D : FixedPairDecomposition O g) (Y : ℕ → L⸨X⸩)
  (F : ℕ → MvPolynomial (Fin 2) L)

theorem local_matrix_bound_iteration (cells : CoreHypotheses) (pow_dvd_of_mem_sup_span : ValuationIntegralityCriterion) (hg : 0 < g) (hD : D.theta_value_entry_nonvanishing)
    (hY : ∀ j ∈ Set.Icc (2 * g) (4 * g + 1), Y j ∈ (D.map O.subtype).ring ∧ laurent_series_condition j (Y j))
    (hF : ∀ j ∈ Set.Icc (2 * g) (4 * g),
      matrix_local_bound j (j + 1) (Y j) (Y (j + 1)) (F j) ∧ (∀ m, (F j).coeff m ∈ O) ∧
        ∀ m, m ≠ Finsupp.single 1 j → m ≠ Finsupp.single 0 (j + 1) → O.valuation ((F j).coeff m) < 1)
    (h0 : ∀ n, (Y (2 * g)).coeff n ∈ O) :
    ∀ j ∈ Set.Icc (2 * g) (4 * g + 1), ∀ n, (Y j).coeff n ∈ O := by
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
  have bounded_field_representation_one : ∀ t ≤ 2 * g + 1, V.valuation (ι (h_loc_19129 (2 * g + t))) = 1 := by
    intro t
    induction t with
    | zero =>
      intro _
      have hj : 2 * g ∈ Set.Icc (2 * g) (4 * g + 1) := ⟨le_rfl, by omega⟩
      refine le_antisymm ((V.valuation_le_one_iff _).mpr ((hG (h_loc_19129 (2 * g))).1.mpr ?_)) (has_independent_restrictions _ hj)
      intro n; rw [h_mem_956 _ hj]; exact h0 n
    | succ t ih =>
      intro ht
      have h := com_102 (2 * g + t) ⟨by omega, by omega⟩
      rw [ih (by omega), one_pow] at h
      have hpos : 2 * g + t ≠ 0 := by omega
      show V.valuation (ι (h_loc_19129 (2 * g + t + 1))) = 1
      refine le_antisymm ?_ ?_
      · exact (pow_le_pow_iff_left₀ zero_le zero_le hpos).mp (by rw [h, one_pow])
      · exact (pow_le_pow_iff_left₀ zero_le zero_le hpos).mp (by rw [h, one_pow])
  intro j hj n
  obtain ⟨h_ne_28, h_loc_6251⟩ := hj
  have e : j = 2 * g + (j - 2 * g) := by omega
  have wed_100 := bounded_field_representation_one (j - 2 * g) (by omega)
  rw [← e] at wed_100
  have combine_arithmetic_bounds : ι (h_loc_19129 j) ∈ V := (V.valuation_le_one_iff _).mp wed_100.le
  have := (hG (h_loc_19129 j)).1.mp combine_arithmetic_bounds n
  rwa [h_mem_956 j ⟨h_ne_28, h_loc_6251⟩] at this

end w_arith.PolynomialLinearAlgebra_1.Genus_1.DerivationEmbeddingInvariance.MvPolynomialValuation
