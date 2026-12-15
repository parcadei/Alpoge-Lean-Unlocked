import P.CoreHypotheses_M83913
import P.LaurentConditionOfNotMem_M61021
import P.ExistsUniformModelThreshold_M25704
import P.ExistsDivisionWithBoundedRemainder_M16577
import P.ExistsMonicRelationOfFinrank_M46096

noncomputable section

open scoped LaurentSeries

namespace w_arith.PolynomialLinearAlgebra_1.Genus_1.OppositeUnipotentFactorization
open w_arith.PolynomialLinearAlgebra_1.Genus_1 MvPolynomial UnipotentPolynomial polynomial_identity_condition_11 PolynomialSubstitution_14

variable {R : Type} [CommRing R]

private theorem snd_exponent_lt_of_weight_lt {a b : ℕ} {m : Fin 2 →₀ ℕ} (h : m 0 * a + m 1 * b < a * b) : m 1 < a := by
  by_contra hc
  push Not at hc
  have : a * b ≤ m 1 * b := Nat.mul_le_mul_right b hc
  nlinarith [Nat.zero_le (m 0 * a)]

private theorem weighted_support_injective_estimate {a b : ℕ} {G : MvPolynomial (Fin 2) R}
    (hinj : Set.InjOn (fun m : Fin 2 →₀ ℕ => m 0 * a + m 1 * b) G.support) {m : Fin 2 →₀ ℕ}
    (hm : m ∈ G.support) :
    ∑ m' ∈ G.support with m' 0 * a + m' 1 * b = m 0 * a + m 1 * b, G.coeff m' = G.coeff m := by
  refine Finset.sum_eq_single_of_mem m (Finset.mem_filter.2 ⟨hm, rfl⟩) fun m' hm' eva_108 => ?_
  rw [Finset.mem_filter] at hm'
  exact absurd (hinj hm'.1 hm hm'.2) eva_108

private theorem unique_local_relation {a b : ℕ} {y z : R⸨X⸩} (hab : a.Coprime b) (hy : laurent_series_condition a y)
    (hz : laurent_series_condition b z) {F F' : MvPolynomial (Fin 2) R} (hF : matrix_local_bound a b y z F)
    (hF' : matrix_local_bound a b y z F') : F = F' := by
  have key : F - F' = (F - X 1 ^ a + X 0 ^ b) - (F' - X 1 ^ a + X 0 ^ b) := by ring
  have hsupp : ∀ m ∈ (F - F').support, m 1 < a := by
    intro m hm
    rw [key] at hm
    rcases Finset.mem_union.1 (MvPolynomial.support_sub _ _ _ hm) with h | h
    · exact snd_exponent_lt_of_weight_lt (hF.2 m h)
    · exact snd_exponent_lt_of_weight_lt (hF'.2 m h)
  have h0 := eq_zero_of_injective_weight_eval hy hz ((weighted_degree_inj_on hab).mono hsupp)
    (by rw [map_sub, hF.1, hF'.1, sub_zero])
  exact sub_eq_zero.1 h0

private theorem coprime_laurent_coeff_estimate {a b : ℕ} {y z : R⸨X⸩} (hab : a.Coprime b) (hy : laurent_series_condition a y)
    (hz : laurent_series_condition b z) {F : MvPolynomial (Fin 2) R} (S : Subring R) (hF : matrix_local_bound a b y z F)
    (hyS : laurent_coeff_condition (S : Set R) a (a * b) y) (h_mem_158 : laurent_coeff_condition (S : Set R) b (a * b) z)
    (m : Fin 2 →₀ ℕ) : F.coeff m ∈ S := by
  set L := F - X 1 ^ a + X 0 ^ b with hL
  have local_measure_eq : F = L + X 1 ^ a - X 0 ^ b := by rw [hL]; ring
  have h_monic_17 : ∀ m : Fin 2 →₀ ℕ, (∀ n < -((m 0 * a + m 1 * b : ℕ) : ℤ), (y ^ m 0 * z ^ m 1).coeff n = 0) ∧
      (y ^ m 0 * z ^ m 1).coeff (-((m 0 * a + m 1 * b : ℕ) : ℤ)) = 1 ∧
      laurent_coeff_condition (S : Set R) (m 0 * a + m 1 * b) (a * b) (y ^ m 0 * z ^ m 1) := by
    intro m
    have h1 := laurent_series_condition_pow hy (m 0)
    have h2 := laurent_series_condition_pow hz (m 1)
    have h12 := FinsuppSpan_2.laurent_series_condition_mul h1 h2
    exact ⟨h12.2, h12.1, laurent_coeff_mul S h1.2 h2.2 (laurent_coeff_pow S hy.2 hyS _) (laurent_coeff_pow S hz.2 h_mem_158 _)⟩
  have h_loc_21108 : aeval ![y, z] L = y ^ b - z ^ a := by
    rw [hL, map_add, map_sub, hF.1]
    simp only [map_pow, aeval_X, Matrix.cons_val_zero, Matrix.cons_val_one]
    ring
  have hinj : Set.InjOn (fun m : Fin 2 →₀ ℕ => m 0 * a + m 1 * b) L.support :=
    (weighted_degree_inj_on hab).mono (fun m hm => snd_exponent_lt_of_weight_lt (hF.2 m hm))
  have h_loc_3728 : ∀ k, ∀ m ∈ L.support, a * b - (m 0 * a + m 1 * b) = k → L.coeff m ∈ S := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
    intro m hm hk
    have h_lt_729 : m 0 * a + m 1 * b < a * b := hF.2 m hm
    set w := m 0 * a + m 1 * b with hw
    have hsum := coeff_aeval_of_total_degree_le y z L (-(w : ℤ))
    rw [← Finset.add_sum_erase _ _ hm, (h_monic_17 m).2.1, mul_one, h_loc_21108] at hsum
    have hlhs : (y ^ b - z ^ a).coeff (-(w : ℤ)) ∈ S := by
      rw [HahnSeries.coeff_sub]
      have e : ((a * b - w : ℕ) : ℤ) - ((b * a : ℕ) : ℤ) = -(w : ℤ) := by
        rw [Nat.cast_sub h_lt_729.le]; push_cast; ring
      have e' : ((a * b - w : ℕ) : ℤ) - ((a * b : ℕ) : ℤ) = -(w : ℤ) := by
        rw [Nat.cast_sub h_lt_729.le]; push_cast; ring
      have h1 := laurent_coeff_pow S hy.2 hyS b (a * b - w) (Nat.sub_le _ _)
      have h2 := laurent_coeff_pow S hz.2 h_mem_158 a (a * b - w) (Nat.sub_le _ _)
      rw [e] at h1
      rw [e'] at h2
      exact S.sub_mem h1 h2
    have h_mem_588 : ∑ m' ∈ L.support.erase m, L.coeff m' * (y ^ m' 0 * z ^ m' 1).coeff (-(w : ℤ)) ∈ S := by
      refine S.sum_mem fun m' hm' => ?_
      obtain ⟨eva_108, hm'⟩ := Finset.mem_erase.1 hm'
      set w' := m' 0 * a + m' 1 * b with hw'
      rcases lt_trichotomy w' w with hlt | heq | hgt
      · rw [(h_monic_17 m').1 _ (by omega), mul_zero]
        exact S.zero_mem
      · exact absurd (hinj hm' hm heq) eva_108
      · have h_lt_61 : w' < a * b := hF.2 m' hm'
        refine S.mul_mem (ih _ (by omega) m' hm' rfl) ?_
        have h3 := (h_monic_17 m').2.2 (w' - w) (by omega)
        have e : ((w' - w : ℕ) : ℤ) - (w' : ℤ) = -(w : ℤ) := by
          rw [Nat.cast_sub hgt.le]; ring
        rw [e] at h3
        exact h3
    have : L.coeff m = (y ^ b - z ^ a).coeff (-(w : ℤ)) -
        ∑ m' ∈ L.support.erase m, L.coeff m' * (y ^ m' 0 * z ^ m' 1).coeff (-(w : ℤ)) := by
      rw [hsum]; ring
    rw [this]
    exact S.sub_mem hlhs h_mem_588
  have h_loc_17299 : ∀ m, L.coeff m ∈ S := by
    intro m
    by_cases hm : m ∈ L.support
    · exact h_loc_3728 _ m hm rfl
    · rw [MvPolynomial.notMem_support_iff.1 hm]
      exact S.zero_mem
  rw [local_measure_eq, MvPolynomial.coeff_sub, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, coeff_X_pow, coeff_X_pow]
  refine S.sub_mem (S.add_mem (h_loc_17299 m) ?_) ?_ <;> split_ifs
  all_goals first | exact S.one_mem | exact S.zero_mem

private theorem local_relation_dvd_vanishing_polynomial {a b : ℕ} {y z : R⸨X⸩} (hb : 0 < b) (hab : a.Coprime b)
    (hy : laurent_series_condition a y) (hz : laurent_series_condition b z) {F G : MvPolynomial (Fin 2) R} (hF : matrix_local_bound a b y z F)
    (hG : aeval ![y, z] G = 0) : F ∣ G := by
  obtain ⟨Q, H, h_loc_5163, hH⟩ := exists_division_with_bounded_remainder (a := a) hb hF.2 G
  have h_ne_zero_173 : H = 0 := eq_zero_of_injective_weight_eval hy hz ((coprime_weight_injective_on_strip hab).mono hH) (by
    have := congrArg (aeval ![y, z]) h_loc_5163
    rw [map_add, map_mul, hF.1, zero_mul, zero_add, hG] at this
    exact this.symm)
  exact ⟨Q, by rw [h_loc_5163, h_ne_zero_173, add_zero]⟩

private theorem local_relation_of_monic_equation [Nontrivial R] {a b : ℕ} (ha : 0 < a) (hab : a.Coprime b) {y z : R⸨X⸩}
    (hy : laurent_series_condition a y) (hz : laurent_series_condition b z) {L : MvPolynomial (Fin 2) R} (hL : ∀ m ∈ L.support, m 1 < a)
    (h : aeval ![y, z] (X 1 ^ a + L) = 0) : matrix_local_bound a b y z (X 1 ^ a + L) := by
  refine ⟨h, ?_⟩
  have hinj : Set.InjOn (fun m : Fin 2 →₀ ℕ => m 0 * a + m 1 * b) L.support :=
    (weighted_degree_inj_on hab).mono hL
  have h_ne_zero_72 : aeval ![y, z] L = -(z ^ a) := by
    rw [map_add] at h
    simp only [map_pow, aeval_X, Matrix.cons_val_one] at h
    exact eq_neg_of_add_eq_zero_right h
  have hza : laurent_series_condition (a * b) (z ^ a) := laurent_series_condition_pow hz a
  have hle : ∀ m ∈ L.support, m 0 * a + m 1 * b ≤ a * b := by
    by_contra hc
    push Not at hc
    obtain ⟨m, hm, hlt⟩ := hc
    obtain ⟨m₀, hm₀, hsup⟩ := Finset.exists_mem_eq_sup L.support ⟨m, hm⟩
      (fun m : Fin 2 →₀ ℕ => m 0 * a + m 1 * b)
    have hmax : ∀ m' ∈ L.support, m' 0 * a + m' 1 * b ≤ m₀ 0 * a + m₀ 1 * b := fun m' hm' =>
      hsup ▸ Finset.le_sup (f := fun m : Fin 2 →₀ ℕ => m 0 * a + m 1 * b) hm'
    have h_loc_15676 : a * b < m₀ 0 * a + m₀ 1 * b := lt_of_lt_of_le hlt (hmax m hm)
    obtain ⟨-, htop⟩ := leading_coeff_binary_aeval hy hz L hmax
    rw [weighted_support_injective_estimate hinj hm₀, h_ne_zero_72, HahnSeries.coeff_neg, hza.2 _ (by push_cast; omega), neg_zero] at htop
    exact (MvPolynomial.mem_support_iff.1 hm₀) htop.symm
  obtain ⟨-, htop⟩ := leading_coeff_binary_aeval (N := a * b) hy hz L hle
  rw [h_ne_zero_72, HahnSeries.coeff_neg, show (-((a * b : ℕ) : ℤ)) = -((a * b : ℕ) : ℤ) from rfl, hza.1] at htop
  set combine_algebra_blocks : Fin 2 →₀ ℕ := Finsupp.single 0 b with hmb
  have h_loc_3895 : combine_algebra_blocks 0 = b := by simp [hmb]
  have h_loc_2518 : combine_algebra_blocks 1 = 0 := by simp [hmb]
  have h_loc_24235 : combine_algebra_blocks 0 * a + combine_algebra_blocks 1 * b = a * b := by rw [h_loc_3895, h_loc_2518]; ring
  have h_mem_192 : combine_algebra_blocks ∈ L.support := by
    by_contra hc
    rw [Finset.sum_eq_zero] at htop
    · exact one_ne_zero (neg_eq_zero.1 htop)
    intro m' hm'
    rw [Finset.mem_filter] at hm'
    exact absurd (weighted_degree_inj_on hab (hL m' hm'.1) (show combine_algebra_blocks 1 < a by rw [h_loc_2518]; exact ha) (hm'.2.trans h_loc_24235.symm)
      ▸ hm'.1) hc
  have h_loc_16179 : L.coeff combine_algebra_blocks = -1 := by
    rw [← h_loc_24235, weighted_support_injective_estimate hinj h_mem_192] at htop
    rw [← htop]
  intro m hm
  have e : X 1 ^ a + L - X 1 ^ a + X 0 ^ b = L + X 0 ^ b := by ring
  rw [e, MvPolynomial.mem_support_iff, AddMonoidAlgebra.coeff_add, Finsupp.add_apply, coeff_X_pow] at hm
  by_cases hmm : combine_algebra_blocks = m
  · subst hmm
    rw [h_loc_16179] at hm
    simp [hmb] at hm
  · have hc : ¬ (Finsupp.single 0 b = m) := fun h' => hmm (hmb.trans h')
    simp only [hc, ↓reduceIte, add_zero] at hm
    have h_loc_22077 : m ∈ L.support := MvPolynomial.mem_support_iff.2 hm
    refine lt_of_le_of_ne (hle m h_loc_22077) fun heq => hmm ?_
    exact (weighted_degree_inj_on hab (hL m h_loc_22077) (show combine_algebra_blocks 1 < a by rw [h_loc_2518]; exact ha) (heq.trans h_loc_24235.symm)).symm

private def map_cell_measure {K : Type} [CommRing K] (ρ : R →+* K) : R⸨X⸩ →+* K⸨X⸩ where
  toFun x := x.map ρ
  map_one' := by
    ext n
    simp only [HahnSeries.map_coeff, HahnSeries.coeff_one]
    split_ifs <;> simp
  map_mul' x y := HahnSeries.map_mul (x := x) (y := y) ρ.toNonUnitalRingHom
  map_zero' := by ext; simp
  map_add' x y := by ext; simp

private theorem coeff_map_laurent {K : Type} [CommRing K] (ρ : R →+* K) (x : R⸨X⸩) (n : ℤ) :
    (map_cell_measure ρ x).coeff n = ρ (x.coeff n) := rfl

private theorem laurent_condition_map_1 {K : Type} [CommRing K] (ρ : R →+* K) {k : ℕ} {y : R⸨X⸩} (hy : laurent_series_condition k y) :
    laurent_series_condition k (map_cell_measure ρ y) :=
  ⟨by rw [coeff_map_laurent, hy.1, map_one], fun n hn => by rw [coeff_map_laurent, hy.2 n hn, map_zero]⟩

private theorem map_bivariate_aeval {K : Type} [CommRing K] (ρ : R →+* K) (y z : R⸨X⸩) (F : MvPolynomial (Fin 2) R) :
    map_cell_measure ρ (aeval ![y, z] F) = aeval ![map_cell_measure ρ y, map_cell_measure ρ z] (MvPolynomial.map ρ F) := by
  have h1 : (map_cell_measure ρ).comp (algebraMap R R⸨X⸩) = (algebraMap K K⸨X⸩).comp ρ := by
    refine RingHom.ext fun c => ?_
    simp only [RingHom.comp_apply, algebra_map_eq_single_zero_3]
    refine HahnSeries.ext (funext fun n => ?_)
    rw [coeff_map_laurent]
    by_cases hn : n = 0
    · subst hn
      simp
    · simp [HahnSeries.coeff_single_of_ne hn]
  have h2 : (fun i => map_cell_measure ρ (![y, z] i)) = ![map_cell_measure ρ y, map_cell_measure ρ z] := by
    funext i
    fin_cases i <;> rfl
  rw [MvPolynomial.aeval_def, MvPolynomial.aeval_def, MvPolynomial.eval₂_map, MvPolynomial.hom_eval₂, h1, h2]

private theorem local_relation_map_compatibility {K : Type} [CommRing K] (ρ : R →+* K) (hρ : Function.Injective ρ)
    {a b : ℕ} (hab : a.Coprime b) {y z : R⸨X⸩} (hy : laurent_series_condition a y) (hz : laurent_series_condition b z)
    {AdmissibleMatrixHypotheses : MvPolynomial (Fin 2) K} (h_monic_23 : matrix_local_bound a b (map_cell_measure ρ y) (map_cell_measure ρ z) AdmissibleMatrixHypotheses) :
    ∃ F, matrix_local_bound a b y z F := by
  have h_loc_16179 : ∀ m, AdmissibleMatrixHypotheses.coeff m ∈ ρ.range := coprime_laurent_coeff_estimate hab (laurent_condition_map_1 ρ hy)
    (laurent_condition_map_1 ρ hz) ρ.range h_monic_23 (fun w _ => ⟨_, (coeff_map_laurent ρ y _).symm⟩)
    (fun w _ => ⟨_, (coeff_map_laurent ρ z _).symm⟩)
  obtain ⟨F, hF⟩ : AdmissibleMatrixHypotheses ∈ Set.range (MvPolynomial.map ρ) := by
    rw [MvPolynomial.mem_range_map_iff_coeffs_subset]
    intro c hc
    obtain ⟨m, -, rfl⟩ := MvPolynomial.mem_coeffs_iff.1 hc
    exact h_loc_16179 m
  have h_inj_138 : Function.Injective (map_cell_measure ρ) := by
    intro x x' hxx
    ext n
    exact hρ (by rw [← coeff_map_laurent, ← coeff_map_laurent, hxx])
  refine ⟨F, h_inj_138 ?_, fun m hm => h_monic_23.2 m ?_⟩
  · rw [map_bivariate_aeval, hF, h_monic_23.1, map_zero]
  · have e : MvPolynomial.map ρ (F - X 1 ^ a + X 0 ^ b) = AdmissibleMatrixHypotheses - X 1 ^ a + X 0 ^ b := by
      simp [hF]
    rw [← e, MvPolynomial.support_map_of_injective _ hρ]
    exact hm

private theorem normalized_gap_basis_relation_1 (core_identity_2 : absolute_polynomial_bound) (polynomial_linear_independence : multivariate_abs_estimate) [IsDomain R] {a b : ℕ}
    (ha : 0 < a) (hab : a.Coprime b) {y z : R⸨X⸩} (hy : laurent_series_condition a y) (hz : laurent_series_condition b z) {g : ℕ}
    (C : FixedPairDecomposition R g) (hC : C.theta_value_entry_nonvanishing) (h_loc_14410 : y ∈ C.ring) (hzC : z ∈ C.ring) : ∃ F, matrix_local_bound a b y z F := by
  let ρ : R →+* FractionRing R := algebraMap R (FractionRing R)
  have hρ : Function.Injective ρ := IsFractionRing.injective R (FractionRing R)
  obtain ⟨uniform_number_field_tuple_estimate, -, -, hmem, -⟩ := (core_identity_2 R g C hC).2.2.2.2.2.1 (FractionRing R) ρ
  have h_loc_9518 := ((polynomial_linear_independence (FractionRing R) g (C.map ρ).ring).2 (C.map ρ) uniform_number_field_tuple_estimate rfl).2.2
  let y' : (C.map ρ).ring := ⟨map_cell_measure ρ y, hmem y h_loc_14410⟩
  let z' : (C.map ρ).ring := ⟨map_cell_measure ρ z, hmem z hzC⟩
  obtain ⟨hfin, hrank⟩ := h_loc_9518 a y' (laurent_condition_map_1 ρ hy) ha
  obtain ⟨L, hL, h_le_3234⟩ := exists_monic_relation_of_finrank_1 (C.map ρ).ring y' z' a hfin hrank
  exact local_relation_map_compatibility ρ hρ hab hy hz
    (local_relation_of_monic_equation ha hab (laurent_condition_map_1 ρ hy) (laurent_condition_map_1 ρ hz) hL h_le_3234)

theorem arithmetic_condition_holds_2 : polynomial_abs_bound_of_valuation_chain := by
  intro core_identity_2 polynomial_linear_independence R _ a b y z ha hb hab hy hz
  exact ⟨fun F F' hF hF' => unique_local_relation hab hy hz hF hF',
    fun F S hF hyS h_mem_158 m => coprime_laurent_coeff_estimate hab hy hz S hF hyS h_mem_158 m,
    fun F G hF hG => local_relation_dvd_vanishing_polynomial hb hab hy hz hF hG,
    fun g C hdom hC h_loc_14410 hzC => by
      have := hdom
      exact normalized_gap_basis_relation_1 core_identity_2 polynomial_linear_independence ha hab hy hz C hC h_loc_14410 hzC⟩

end w_arith.PolynomialLinearAlgebra_1.Genus_1.OppositeUnipotentFactorization
