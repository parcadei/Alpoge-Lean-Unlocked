module
public import P.CompactChartDensityGluing_M69642
public import P.ExistsIntermediateFieldWithIndepGenera_M67832
public import P.FieldRangeLeOfRatiosGenerate_M75980
public import P.IntegralZeroSetBounds_M47483
import P.FinitePointModificationCongr_M12300
import P.LocalizedIndicatorWeightSubEq_M07097
import P.DataReindexShift_M26028

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators
noncomputable section
namespace com_125
open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone

variable {A : DenseRationalPlaceSystem}

theorem exists_nonzero_smul_of_cross_eq {K : Type} [Field K] {x y : K × K} (hx : x ≠ 0) (hy : y ≠ 0)
    (h : x.1 * y.2 = x.2 * y.1) : ∃ c : K, c ≠ 0 ∧ x = c • y := by
  by_cases h2 : y.2 = 0
  · have h1 : y.1 ≠ 0 := fun h1 => hy (Prod.ext h1 h2)
    have hx2 : x.2 = 0 := by
      have h' : x.2 * y.1 = 0 := by rw [← h, h2, mul_zero]
      exact (mul_eq_zero.1 h').resolve_right h1
    refine ⟨x.1 / y.1, fun hc => hx (Prod.ext ?_ hx2), Prod.ext ?_ ?_⟩
    · rcases div_eq_zero_iff.1 hc with h' | h'
      · exact h'
      · exact absurd h' h1
    · simp only [Prod.smul_fst, smul_eq_mul]
      rw [div_mul_cancel₀ _ h1]
    · simp only [Prod.smul_snd, smul_eq_mul]
      rw [h2, mul_zero]
      exact hx2
  · refine ⟨x.2 / y.2, fun hc => hx ?_, Prod.ext ?_ ?_⟩
    · have hx2 : x.2 = 0 := by
        rcases div_eq_zero_iff.1 hc with h' | h'
        · exact h'
        · exact absurd h' h2
      have h' : x.1 * y.2 = 0 := by rw [h, hx2, zero_mul]
      exact Prod.ext ((mul_eq_zero.1 h').resolve_right h2) hx2
    · simp only [Prod.smul_fst, smul_eq_mul]
      rw [div_mul_eq_mul_div, eq_div_iff h2]
      exact h
    · simp only [Prod.smul_snd, smul_eq_mul]
      rw [div_mul_cancel₀ _ h2]

theorem field_range_ne_zero {K : Type} [Field K] (s : OnePoint K) : weighted_atlas_transform.field_range_le_of_ratios_generate s ≠ 0 := by
  induction s using OnePoint.rec with
  | infty => simp [weighted_atlas_transform.field_range_le_of_ratios_generate]
  | coe a => simp [weighted_atlas_transform.field_range_le_of_ratios_generate]

theorem coprime_pair_cast_ne_zero {K : Type} [Field K] (P : ℕ) [CharP K P] (hP : P ≠ 1) {p : ℤ × ℤ}
    (hp : IsCoprime p.1 p.2) : ((p.1 : K), (p.2 : K)) ≠ 0 := by
  intro h
  have h1 : (p.1 : K) = 0 := congrArg Prod.fst h
  have h2 : (p.2 : K) = 0 := congrArg Prod.snd h
  rw [CharP.intCast_eq_zero_iff K P] at h1 h2
  obtain ⟨a, b, hab⟩ := hp
  have h3 : (P : ℤ) ∣ 1 := by rw [← hab]; exact dvd_add (dvd_mul_of_dvd_right h1 a) (dvd_mul_of_dvd_right h2 b)
  exact hP (by exact_mod_cast Int.eq_one_of_dvd_one (by positivity) h3)

theorem cast_int_matrix_apply {K : Type} [Field K] {m n : Type} [Fintype m] [Fintype n] (t : Matrix m n ℤ) (i : m) (j : n) :
    cast_int_matrix K t i j = (t i j : K) := by
  simp [cast_int_matrix]

theorem det_cast_int_matrix_eq_one {K : Type} [Field K] (t : Matrix (Fin 2) (Fin 2) ℤ) (h : t.det = 1) :
    (cast_int_matrix K t).det = 1 := by
  have e : cast_int_matrix K t = (Int.castRingHom K).mapMatrix t := by
    ext i j
    simp [cast_int_matrix_apply]
  rw [e, ← RingHom.map_det, h, map_one]

def unimodular_family_construction {k : ℕ} (exists_factorial_unit_threshold_of_std : Fin k → Matrix (Fin 2) (Fin 2) ℤ) (dif_105 : ∀ v, (exists_factorial_unit_threshold_of_std v).det = 1)
    (hap : Pairwise fun v w => exists_factorial_unit_threshold_of_std v 0 0 * exists_factorial_unit_threshold_of_std w 0 1 - exists_factorial_unit_threshold_of_std v 0 1 * exists_factorial_unit_threshold_of_std w 0 0 ≠ 0) (y : Fin k → A.M.F) (R : ℕ)
    (hy : ∀ v, weighted_atlas_transform.is_bounded_integral_filtration (y v) R) : weighted_atlas_transform.Data_1 A.M k where
  g v := cast_int_matrix ℚ (exists_factorial_unit_threshold_of_std v)
  det v := by
    rw [det_cast_int_matrix_eq_one _ (dif_105 v)]
    exact one_ne_zero
  exists_uniform_weight_relation v w hvw := by
    simp only [cast_int_matrix_apply]
    exact_mod_cast sub_ne_zero.1 (hap hvw)
  z := y
  R _ := R
  int := hy

theorem filtration_shift_zero {L : Type*} [CompleteValuedLattice L] (x : Mri_100 L) : x.represents_ultralimit_scalar_action 0 = x :=
  Mri_100.ext (funext fun a => by simp)

theorem filtration_level_of_bounded_integral {K : Type} [Field K] {M : Fin_101.{0} K} {z : M.F} {R : ℕ} (h : weighted_atlas_transform.is_bounded_integral_filtration z R) :
    filtration_level_condition z R := by
  refine ⟨h.2.1, fun a ha => ?_⟩
  rw [h.1 a]
  refine le_antisymm ?_ bot_le
  rw [← h.2.2]
  apply z.anti
  have h1 : (R : ℤ) < ⌈a⌉ := Int.lt_ceil.2 (by exact_mod_cast ha)
  have h2 : (R : ℤ) + 1 ≤ ⌈a⌉ := h1
  exact_mod_cast h2

theorem finite_fiber_map_eq {K : Type} [Field K] [Infinite K] {M : Fin_101.{0} K} {k : ℕ} (D : weighted_atlas_transform.Data_1 M k) {x y : K × K}
    (hx : x ≠ 0) (hy : D.uniform_polynomial_criterion y) (h : x.1 * y.2 = x.2 * y.1) : D.exi_107.exi_113 x = D.exi_113 y := by
  obtain ⟨c, hc, rfl⟩ := exists_nonzero_smul_of_cross_eq hx hy.1 h
  rw [weighted_atlas_transform.data_reindex_shift D D (Function.Embedding.refl _) 0 (fun v => ⟨1, by simp⟩)
    (fun v => by simp [filtration_shift_zero]) (fun w hw => absurd (Set.mem_range_self w) hw) y c hc]
  simp only [Pi.zero_apply, Finset.sum_const_zero, Int.cast_zero, filtration_shift_zero]
  exact weighted_atlas_transform.Data_1.fiber_value_eq_of_criterion D hy
theorem coprime_pair_unimodular_family {k : ℕ} {exists_factorial_unit_threshold_of_std : Fin k → Matrix (Fin 2) (Fin 2) ℤ} (dif_105 : ∀ v, (exists_factorial_unit_threshold_of_std v).det = 1)
    (hap : Pairwise fun v w => exists_factorial_unit_threshold_of_std v 0 0 * exists_factorial_unit_threshold_of_std w 0 1 - exists_factorial_unit_threshold_of_std v 0 1 * exists_factorial_unit_threshold_of_std w 0 0 ≠ 0) {p : ℤ × ℤ} (hp : IsCoprime p.1 p.2)
    (hoff : ∀ v, exists_factorial_unit_threshold_of_std v 0 0 * p.1 + exists_factorial_unit_threshold_of_std v 0 1 * p.2 ≠ 0) (y : Fin k → A.M.F) (R : ℕ) (hy : ∀ v, weighted_atlas_transform.is_bounded_integral_filtration (y v) R) :
    (unimodular_family_construction exists_factorial_unit_threshold_of_std dif_105 hap y R hy).uniform_polynomial_criterion (eventually_bounded_family_relation_of_mem_adjoin p) := by
  refine ⟨coprime_pair_cast_ne_zero 0 zero_ne_one hp, fun v => ?_⟩
  show cast_int_matrix ℚ (exists_factorial_unit_threshold_of_std v) 0 0 * (p.1 : ℚ) + cast_int_matrix ℚ (exists_factorial_unit_threshold_of_std v) 0 1 * (p.2 : ℚ) ≠ 0
  rw [cast_int_matrix_apply, cast_int_matrix_apply]
  exact_mod_cast hoff v

theorem coprime_matrix_estimate {k : ℕ} {exists_factorial_unit_threshold_of_std : Fin k → Matrix (Fin 2) (Fin 2) ℤ} (dif_105 : ∀ v, (exists_factorial_unit_threshold_of_std v).det = 1)
    (hap : Pairwise fun v w => exists_factorial_unit_threshold_of_std v 0 0 * exists_factorial_unit_threshold_of_std w 0 1 - exists_factorial_unit_threshold_of_std v 0 1 * exists_factorial_unit_threshold_of_std w 0 0 ≠ 0) {p : ℤ × ℤ} (hp : IsCoprime p.1 p.2)
    (hoff : ∀ v, exists_factorial_unit_threshold_of_std v 0 0 * p.1 + exists_factorial_unit_threshold_of_std v 0 1 * p.2 ≠ 0) {nd : Fin k → OnePoint ℚ}
    (hnd : ∀ v, (exists_factorial_unit_threshold_of_std v 0 0 : ℚ) * (weighted_atlas_transform.field_range_le_of_ratios_generate (nd v)).1 + (exists_factorial_unit_threshold_of_std v 0 1 : ℚ) * (weighted_atlas_transform.field_range_le_of_ratios_generate (nd v)).2 = 0)
    {N : Finset (OnePoint ℚ)} (hN : ∀ u, u ∈ N ↔ u ∈ Set.range nd) (z : OnePoint ℚ → A.M.F) {R : ℕ}
    (hz : ∀ v, weighted_atlas_transform.is_bounded_integral_filtration (z (nd v)) R) {s : OnePoint ℚ} (hs : (weighted_atlas_transform.field_range_le_of_ratios_generate s).1 * p.2 = (weighted_atlas_transform.field_range_le_of_ratios_generate s).2 * p.1) :
    filtered_interpolant N z R s = (unimodular_family_construction exists_factorial_unit_threshold_of_std dif_105 hap (fun v => z (nd v)) R hz).exi_113 (eventually_bounded_family_relation_of_mem_adjoin p) := by
  rw [interpolation_data_estimate (unimodular_family_construction exists_factorial_unit_threshold_of_std dif_105 hap (fun v => z (nd v)) R hz) N z R nd hN
    (fun v => by
      show cast_int_matrix ℚ (exists_factorial_unit_threshold_of_std v) 0 0 * (weighted_atlas_transform.field_range_le_of_ratios_generate (nd v)).1 + cast_int_matrix ℚ (exists_factorial_unit_threshold_of_std v) 0 1 * (weighted_atlas_transform.field_range_le_of_ratios_generate (nd v)).2 = 0
      rw [cast_int_matrix_apply, cast_int_matrix_apply]
      exact hnd v) (fun v => rfl) (fun v => le_rfl) s]
  exact finite_fiber_map_eq _ (field_range_ne_zero s) (coprime_pair_unimodular_family dif_105 hap hp hoff _ R hz) hs

end com_125
