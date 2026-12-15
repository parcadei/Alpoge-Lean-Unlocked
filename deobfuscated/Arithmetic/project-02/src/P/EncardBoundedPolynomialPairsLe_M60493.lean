import P.ModelLiftingPrinciples_M83199
import P.CardSigmaRangeOpenInterval_M47422
import P.EqZeroOfInjectiveWeightEval_M89879
import P.RemainderUniqueOfDvdSub_M95203
import P.ExistsApproximateLocalProjectors_M49866

noncomputable section

open MvPolynomial
open scoped LaurentSeries

namespace w_arith.PolynomialLinearAlgebra_1.PolynomialHeights_1.DifferentialIntegration.curve_open_pair_data.EtaleChartCoefficients

open w_arith.PolynomialLinearAlgebra_1.PolynomialHeights_1

variable {R : Type} [CommRing R]

def chart_coefficient (F : CommonFormallyEtaleHypersurfaceChart R) (i k : ℕ) : R :=
  ∑ m ∈ F.support.filter (fun m => m 0 = i ∧ m 2 = k), F.coeff m

lemma chart_coefficient_map {R' : Type} [CommRing R'] (φ : R →+* R') (F : CommonFormallyEtaleHypersurfaceChart R) (i k : ℕ) :
    chart_coefficient (map φ F) i k = φ (chart_coefficient F i k) := by
  unfold chart_coefficient
  rw [map_sum]
  have hsub : (map φ F).support.filter (fun m => m 0 = i ∧ m 2 = k) ⊆
      F.support.filter (fun m => m 0 = i ∧ m 2 = k) :=
    Finset.filter_subset_filter _ (support_map_subset φ F)
  rw [Finset.sum_subset hsub]
  · exact Finset.sum_congr rfl fun m _ => coeff_map φ F m
  · intro m definable_is_homogeneous hm
    by_contra h
    exact hm (Finset.mem_filter.mpr ⟨mem_support_iff.mpr h, (Finset.mem_filter.mp definable_is_homogeneous).2⟩)

def encard_bounded_polynomial_pairs_le (δ : ℕ) : Fin (prime_matrix_condition_of_siegel_geometry δ) ≃ ((Finset.range δ).sigma fun k => Finset.Ioo 0 k) :=
  (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, DifferentialIntegration.curve_open_pair_data.NatFinset.card_sigma_range_open_interval])).symm



def flatten_polynomial_algebra (D : ℕ) (m : Fin 3 →₀ ℕ) : Fin 3 →₀ ℕ :=
  Finsupp.single 0 (m 0) + Finsupp.single 1 (D - m 0 - m 2) + Finsupp.single 2 (m 2)

lemma flatten_exponent_coordinates (D : ℕ) (m : Fin 3 →₀ ℕ) :
    flatten_polynomial_algebra D m 0 = m 0 ∧ flatten_polynomial_algebra D m 1 = D - m 0 - m 2 ∧ flatten_polynomial_algebra D m 2 = m 2 := by
  simp [flatten_polynomial_algebra]

def exists_homogeneous_extension (D : ℕ) (F : CommonFormallyEtaleHypersurfaceChart R) : CommonFormallyEtaleHypersurfaceChart R :=
  ∑ m ∈ F.support, monomial (flatten_polynomial_algebra D m) (F.coeff m)

lemma degree_flatten_polynomial {D : ℕ} {m : Fin 3 →₀ ℕ} (h : m 0 + m 2 ≤ D) : (flatten_polynomial_algebra D m).degree = D := by
  rw [Finsupp.degree_eq_sum, Fin.sum_univ_three]
  obtain ⟨h0, h1, h2⟩ := flatten_exponent_coordinates D m
  rw [h0, h1, h2]
  omega

lemma exponent_le_of_total_degree {F : CommonFormallyEtaleHypersurfaceChart R} {m : Fin 3 →₀ ℕ} (hm : m ∈ F.support) : m 0 + m 2 ≤ F.totalDegree := by
  have := le_totalDegree hm
  rw [Finsupp.sum_fintype _ _ (by simp), Fin.sum_univ_three] at this
  omega

lemma homogenize_is_homogeneous {F : CommonFormallyEtaleHypersurfaceChart R} {D : ℕ} (hD : F.totalDegree ≤ D) :
    (exists_homogeneous_extension D F).IsHomogeneous D := by
  apply IsHomogeneous.sum
  intro m hm
  apply isHomogeneous_monomial
  exact degree_flatten_polynomial ((exponent_le_of_total_degree hm).trans hD)

lemma aeval_weighted_homogenization_1 {X : Fin 3 → R⸨X⸩} (h1 : X 1 = 1) (D : ℕ) (F : CommonFormallyEtaleHypersurfaceChart R) :
    aeval X (exists_homogeneous_extension D F) = aeval X F := by
  conv_rhs => rw [F.as_sum]
  simp only [exists_homogeneous_extension, map_sum, aeval_monomial, Finsupp.prod_pow, Fin.prod_univ_three]
  refine Finset.sum_congr rfl fun m _ => ?_
  obtain ⟨h0, h_loc_21736, h2⟩ := flatten_exponent_coordinates D m
  rw [h0, h_loc_21736, h2, h1]
  simp

lemma flatten_eq_iff_coordinates_eq (D : ℕ) (m t : Fin 3 →₀ ℕ) : flatten_polynomial_algebra D m = flatten_polynomial_algebra D t ↔ m 0 = t 0 ∧ m 2 = t 2 := by
  constructor
  · intro h
    exact ⟨by simpa [(flatten_exponent_coordinates D m).1, (flatten_exponent_coordinates D t).1] using congrArg (· 0) h,
      by simpa [(flatten_exponent_coordinates D m).2.2, (flatten_exponent_coordinates D t).2.2] using congrArg (· 2) h⟩
  · rintro ⟨h0, h2⟩
    simp only [flatten_polynomial_algebra, h0, h2]

lemma degree_of_homogeneous_extension_lt {F : CommonFormallyEtaleHypersurfaceChart R} {δ D : ℕ} (hF : degreeOf 2 F < δ) :
    degreeOf 2 (exists_homogeneous_extension D F) < δ := by
  have hδ : 0 < δ := lt_of_le_of_lt (Nat.zero_le _) hF
  rw [degreeOf_lt_iff hδ] at hF ⊢
  intro b hb
  obtain ⟨m, hm, hb'⟩ := Finset.mem_biUnion.mp (MvPolynomial.support_sum hb)
  rw [Finset.mem_singleton.mp (support_monomial_subset hb'), (flatten_exponent_coordinates D m).2.2]
  exact hF m hm

lemma coeff_homogeneous_extension (D : ℕ) (F : CommonFormallyEtaleHypersurfaceChart R) (t : Fin 3 →₀ ℕ) :
    (exists_homogeneous_extension D F).coeff (flatten_polynomial_algebra D t) = chart_coefficient F (t 0) (t 2) := by
  simp only [exists_homogeneous_extension, coeff_sum, coeff_monomial, flatten_eq_iff_coordinates_eq, chart_coefficient]
  rw [Finset.sum_filter]

lemma chart_coeff_eq_zero_of_eval_eq_zero {D' : Type} [CommRing D'] [IsDomain D'] (hK : integral_field_extension_condition_2) {δ : ℕ} {G : CommonFormallyEtaleHypersurfaceChart D'}
    {X : Fin 3 → D'⸨X⸩} (hP : chart_series_condition δ G X) {F : CommonFormallyEtaleHypersurfaceChart D'} (hF : degreeOf 2 F < δ)
    (h0 : aeval X F = 0) (i k : ℕ) : chart_coefficient F i k = 0 := by
  set D := F.totalDegree + i + k
  have hH := homogenize_is_homogeneous (F := F) (D := D) (by omega)
  have hz := DifferentialIntegration.curve_open_pair_data.PolynomialDomain.eq_zero_of_injective_weight_eval hK hP hH (degree_of_homogeneous_extension_lt hF)
    (by rw [aeval_weighted_homogenization_1 hP.2.2.2.2.1, h0])
  have := coeff_homogeneous_extension D F (Finsupp.single 0 i + Finsupp.single 2 k)
  rw [hz, AddMonoidAlgebra.coeff_zero] at this
  simpa using this.symm




def singular_chart_of_series {δ : ℕ} {G : CommonFormallyEtaleHypersurfaceChart R} {X : Fin 3 → R⸨X⸩} (hP : chart_series_condition δ G X) (M : ℕ) : CommonFormallyEtaleHypersurfaceChart R :=
  if hM : 1 ≤ M then Classical.choose ((Classical.choose_spec (DifferentialIntegration.curve_open_pair_data.PolynomialComposition_3.exists_approximate_local_projectors hP hM)).1 :
    ∃ F : CommonFormallyEtaleHypersurfaceChart R, aeval X F = _) else 1

def refine_singular_chart {δ : ℕ} {G : CommonFormallyEtaleHypersurfaceChart R} {X : Fin 3 → R⸨X⸩} (hP : chart_series_condition δ G X) (M : ℕ) : CommonFormallyEtaleHypersurfaceChart R :=
  if hδ : 0 < δ then Classical.choose (Classical.choose_spec (DifferentialIntegration.curve_open_pair_data.EtaleChartComparison.exists_homogeneous_division_remainder hδ hP.1
    hP.2.2.1 (homogenize_is_homogeneous (F := singular_chart_of_series hP M) le_rfl))) else 0


lemma chart_series_map (hB : number_field_absolute_value_comparison_2) {δ : ℕ} {G : CommonFormallyEtaleHypersurfaceChart R} {X : Fin 3 → R⸨X⸩} (hP : chart_series_condition δ G X)
    {R' : Type} [CommRing R'] (φ : R →+* R') :
    chart_series_condition δ (map φ G) (fun i => (X i).map φ) := by
  obtain ⟨hG, hS, h1, h_loc_24386, hX1, ρ, hρ⟩ := hP
  refine ⟨hG.map φ, ?_, ?_, ?_, ?_, ρ.map φ, ?_⟩
  · intro L _ ψ x hx hd
    apply hS L (ψ.comp φ) x
    · simpa [eval₂_map] using hx
    · intro i
      simpa [eval₂_map, pderiv_map] using hd i
  · simp [coeff_map, h1]
  · show (X 0).map φ = _
    rw [h_loc_24386]
    exact (HahnSeries.map_single (f := (φ : R →+* R').toMonoidWithZeroHom.toZeroHom)).trans (by simp)
  · show (X 1).map φ = _
    rw [hX1]
    exact HahnSeries.map_one (φ : R →+* R').toMonoidWithZeroHom
  · have := (hB δ R G hG).2 _ _ _ hρ |>.2.1 R' φ
    convert this using 2
    funext i
    fin_cases i <;> simp


section Domain

variable {D : Type} [CommRing D] [IsDomain D]

def laurent_chart_condition (δ : ℕ) (X : Fin 3 → D⸨X⸩) (E : ℕ → CommonFormallyEtaleHypersurfaceChart D) : Prop := ∀ n, degreeOf 2 (E n) < δ ∧
  (∃ u ∈ (aeval X : CommonFormallyEtaleHypersurfaceChart D →ₐ[D] D⸨X⸩).range, 1 - aeval X (E n) = X 2 ^ (n + 1) * u) ∧
  (∃ w ∈ (aeval X : CommonFormallyEtaleHypersurfaceChart D →ₐ[D] D⸨X⸩).range, X 2 ^ (n + 1) * aeval X (E n) = X 0 ^ (n + 1) * w) ∧
  (∃ t ∈ (aeval X : CommonFormallyEtaleHypersurfaceChart D →ₐ[D] D⸨X⸩).range, aeval X (E n) * X 2 = X 0 * t)

def chart_sequence_coordinates {S : Type} [CommRing S] (δ : ℕ) (E : ℕ → CommonFormallyEtaleHypersurfaceChart S) (n : ℕ) : Fin (prime_matrix_condition_of_siegel_geometry δ) → S :=
  fun ι => if (encard_bounded_polynomial_pairs_le δ ι).1.2 ≤ n + 1 then chart_coefficient (E n) (n + 1 - (encard_bounded_polynomial_pairs_le δ ι).1.2) (encard_bounded_polynomial_pairs_le δ ι).1.1 else 0

end Domain

def map_laurent_series_coefficients {R' : Type} [CommRing R'] (φ : R →+* R') : R⸨X⸩ →+* R'⸨X⸩ where
  toFun x := x.map φ
  map_one' := by ext n; simp [HahnSeries.coeff_one]
  map_mul' x y := HahnSeries.map_mul (φ : R →ₙ+* R')
  map_zero' := by ext; simp
  map_add' x y := by ext; simp

lemma laurent_hom_eq_map {R' : Type} [CommRing R'] (φ : R →+* R') (x : R⸨X⸩) : map_laurent_series_coefficients φ x = x.map φ := rfl

lemma aeval_map_comm {R' : Type} [CommRing R'] (φ : R →+* R') (X : Fin 3 → R⸨X⸩) (F : CommonFormallyEtaleHypersurfaceChart R) :
    aeval (fun i => (X i).map φ) (map φ F) = map_laurent_series_coefficients φ (aeval X F) := by
  induction F using MvPolynomial.induction_on with
  | C a =>
    simp only [map_C, aeval_C]
    ext n
    rw [laurent_hom_eq_map]
    simp only [HahnSeries.algebraMap_apply', PowerSeries.algebraMap_apply, HahnSeries.ofPowerSeries_C,
      HahnSeries.C_apply, Algebra.algebraMap_self, RingHom.id_apply]
    rw [HahnSeries.map_coeff, HahnSeries.coeff_single, HahnSeries.coeff_single]
    split_ifs <;> simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p i hp =>
    rw [map_mul (map φ), map_X, map_mul, hp, aeval_X, map_mul (aeval X), aeval_X, map_mul]
    rfl

lemma mapped_series_mem_aeval_range {R' : Type} [CommRing R'] (φ : R →+* R') {X : Fin 3 → R⸨X⸩} {u : R⸨X⸩}
    (hu : u ∈ (aeval X : CommonFormallyEtaleHypersurfaceChart R →ₐ[R] R⸨X⸩).range) :
    map_laurent_series_coefficients φ u ∈ (aeval (fun i => (X i).map φ) : CommonFormallyEtaleHypersurfaceChart R' →ₐ[R'] R'⸨X⸩).range := by
  obtain ⟨U, rfl⟩ := hu
  exact ⟨map φ U, aeval_map_comm φ X U⟩

lemma degree_of_map_le_1 {R' : Type} [CommRing R'] (φ : R →+* R') (F : CommonFormallyEtaleHypersurfaceChart R) :
    degreeOf 2 (map φ F) ≤ degreeOf 2 F := by
  rw [degreeOf_def, degreeOf_def]
  exact Multiset.count_le_of_le _ (by
    simp only [degrees_def]
    exact Finset.sup_mono (support_map_subset φ F))

lemma exists_chart_series_remainder {δ : ℕ} {G : CommonFormallyEtaleHypersurfaceChart R} {X : Fin 3 → R⸨X⸩} (hP : chart_series_condition δ G X) {M : ℕ} (hM : 1 ≤ M) :
    (∃ u ∈ (aeval X : CommonFormallyEtaleHypersurfaceChart R →ₐ[R] R⸨X⸩).range, 1 - aeval X (singular_chart_of_series hP M) = X 2 ^ M * u) ∧
    (∃ w ∈ (aeval X : CommonFormallyEtaleHypersurfaceChart R →ₐ[R] R⸨X⸩).range, X 2 ^ M * aeval X (singular_chart_of_series hP M) = X 0 ^ M * w) ∧
    (∃ t ∈ (aeval X : CommonFormallyEtaleHypersurfaceChart R →ₐ[R] R⸨X⸩).range, aeval X (singular_chart_of_series hP M) * X 2 = X 0 * t) := by
  have hspec := Classical.choose_spec (DifferentialIntegration.curve_open_pair_data.PolynomialComposition_3.exists_approximate_local_projectors hP hM)
  have com_102 : aeval X (singular_chart_of_series hP M) = Classical.choose
      (DifferentialIntegration.curve_open_pair_data.PolynomialComposition_3.exists_approximate_local_projectors hP hM) := by
    unfold singular_chart_of_series
    rw [dif_pos hM]
    exact Classical.choose_spec (hspec.1 : ∃ F : CommonFormallyEtaleHypersurfaceChart R, aeval X F = _)
  rw [com_102]
  exact hspec.2

lemma homogenization_division_identity {δ : ℕ} {G : CommonFormallyEtaleHypersurfaceChart R} {X : Fin 3 → R⸨X⸩} (hP : chart_series_condition δ G X) (hδ : 0 < δ) (M : ℕ) :
    degreeOf 2 (refine_singular_chart hP M) < δ ∧ ∃ Q, exists_homogeneous_extension (singular_chart_of_series hP M).totalDegree (singular_chart_of_series hP M) =
      G * Q + refine_singular_chart hP M := by
  unfold refine_singular_chart
  rw [dif_pos hδ]
  have hspec := Classical.choose_spec (Classical.choose_spec (DifferentialIntegration.curve_open_pair_data.EtaleChartComparison.exists_homogeneous_division_remainder hδ hP.1
    hP.2.2.1 (homogenize_is_homogeneous (F := singular_chart_of_series hP M) le_rfl)))
  exact ⟨hspec.2.1, _, hspec.2.2⟩

lemma reduced_chart_degree_lt {δ : ℕ} {G : CommonFormallyEtaleHypersurfaceChart R} {X : Fin 3 → R⸨X⸩} (hP : chart_series_condition δ G X) (hδ : 0 < δ)
    (M : ℕ) : degreeOf 2 (refine_singular_chart hP M) < δ := (homogenization_division_identity hP hδ M).1

lemma aeval_reduced_chart_eq {δ : ℕ} {G : CommonFormallyEtaleHypersurfaceChart R} {X : Fin 3 → R⸨X⸩} (hP : chart_series_condition δ G X) (hδ : 0 < δ) (M : ℕ) :
    aeval X (refine_singular_chart hP M) = aeval X (singular_chart_of_series hP M) := by
  obtain ⟨Q, hQ⟩ := (homogenization_division_identity hP hδ M).2
  obtain ⟨ρ, hρ⟩ := hP.2.2.2.2.2
  have := congrArg (aeval X) hQ
  rw [aeval_weighted_homogenization_1 hP.2.2.2.2.1, map_add, map_mul, hρ.1, zero_mul, zero_add] at this
  exact this.symm

lemma series_condition_map_1 (hB : number_field_absolute_value_comparison_2) {δ : ℕ} {G : CommonFormallyEtaleHypersurfaceChart R} {X : Fin 3 → R⸨X⸩} (hP : chart_series_condition δ G X)
    {R' : Type} [CommRing R'] [IsDomain R'] (φ : R →+* R') :
    laurent_chart_condition δ (fun i => (X i).map φ) (fun n => map φ (refine_singular_chart hP (n + 1))) := by
  have hδ : 0 < δ := by
    by_contra prime_bound_le
    obtain rfl : δ = 0 := by omega
    have hlo_156 : (1 : R) = 0 := by
      have hc : G.coeff 0 = 1 := by simpa using hP.2.2.1
      rcases eq_or_ne G 0 with hne_106 | hne_106
      · simp [hne_106] at hc
        exact hc.symm
      · have ht := hP.1.totalDegree hne_106
        have analytic_polynomial_condition_13 : G = C 1 := by
          rw [totalDegree_eq_zero_iff_eq_C] at ht
          rw [ht, hc]
        obtain ⟨ρ, hρ⟩ := hP.2.2.2.2.2
        have h0 := hρ.1
        rw [analytic_polynomial_condition_13, aeval_C, map_one] at h0
        simpa using congrArg (fun x : R⸨X⸩ => x.coeff 0) h0
    have := φ.map_one
    rw [hlo_156, map_zero] at this
    exact zero_ne_one this
  intro n
  have hM : 1 ≤ n + 1 := by omega
  obtain ⟨hu, hw, ht⟩ := exists_chart_series_remainder hP hM
  have com_102 : aeval (fun i => (X i).map φ) (map φ (refine_singular_chart hP (n + 1))) =
      map_laurent_series_coefficients φ (aeval X (singular_chart_of_series hP (n + 1))) := by
    rw [aeval_map_comm, aeval_reduced_chart_eq hP hδ]
  have hX : ∀ i, (X i).map φ = map_laurent_series_coefficients φ (X i) := fun i => rfl
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact lt_of_le_of_lt (degree_of_map_le_1 φ _) (reduced_chart_degree_lt hP hδ _)
  · obtain ⟨u, hu, he⟩ := hu
    refine ⟨map_laurent_series_coefficients φ u, mapped_series_mem_aeval_range φ hu, ?_⟩
    beta_reduce
    rw [com_102, hX, ← map_one (map_laurent_series_coefficients φ), ← map_sub, he, map_mul, map_pow]
  · obtain ⟨w, hw, he⟩ := hw
    refine ⟨map_laurent_series_coefficients φ w, mapped_series_mem_aeval_range φ hw, ?_⟩
    beta_reduce
    rw [com_102, hX, hX, ← map_pow, ← map_mul, he, map_mul, map_pow]
  · obtain ⟨t, ht, he⟩ := ht
    refine ⟨map_laurent_series_coefficients φ t, mapped_series_mem_aeval_range φ ht, ?_⟩
    beta_reduce
    rw [com_102, hX, hX, ← map_mul, he, map_mul]

lemma coefficient_family_map {δ : ℕ} {G : CommonFormallyEtaleHypersurfaceChart R} {X : Fin 3 → R⸨X⸩} (hP : chart_series_condition δ G X)
    {R' : Type} [CommRing R'] (φ : R →+* R') (n : ℕ) :
    chart_sequence_coordinates δ (fun n => map φ (refine_singular_chart hP (n + 1))) n = φ ∘ chart_sequence_coordinates δ (fun n => refine_singular_chart hP (n + 1)) n := by
  funext ι
  simp only [chart_sequence_coordinates, Function.comp_apply]
  split_ifs
  · exact chart_coefficient_map φ _ _ _
  · exact (map_zero φ).symm

end w_arith.PolynomialLinearAlgebra_1.PolynomialHeights_1.DifferentialIntegration.curve_open_pair_data.EtaleChartCoefficients
