import P.AdmissiblePairOfWeightNonpos_M74285
import P.PrimeModelLiftEstimate_M07507
import P.PrimeIdealExtensionStep_M48617
import P.IndicatorTransformAtSix_M02152

open scoped NNReal BigOperators
noncomputable section
namespace w_arith.E.PrimePowerResidues
open Ari_102 Ari_102.PrimeLocalAnalysis Ari_102.PrimeLocalAnalysis.ModularMeasures MetricCone

namespace scaled_measure_domination

theorem level_le_mul_degree {η η' l ρ μ : ℝ} (hl : 0 ≤ l) (hρ : 1 ≤ ρ) (hη : η = η' + 2 / ρ)
    (hμ : μ ∈ exists_group_factorization η' l) :
    l ≤ ρ * (exists_bounded_degree_map η l μ : ℝ) := by
  obtain ⟨h₁, h₂⟩ := hμ
  have ρ₀ : 0 < ρ := by linarith
  have key : l / ρ ≤ min (specialize_at_vanishing_parameter η l - μ) (2 * μ - 2 * lo η l) := by
    simp only [lo, specialize_at_vanishing_parameter] at h₁ h₂ ⊢
    subst hη
    have e₁ : l * (1 + (η' + 2 / ρ) / 2) = l * (1 + η' / 2) + l / ρ := by ring
    have e₂ : l * (1 - (η' + 2 / ρ) / 4) = l * (1 - η' / 4) - l / ρ / 2 := by ring
    rw [e₁, e₂]
    exact le_min (by linarith) (by linarith)
  rw [exists_bounded_degree_map, Real.coe_toNNReal _ ((div_nonneg hl ρ₀.le).trans key)]
  calc l = ρ * (l / ρ) := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left key ρ₀.le

variable {p : ℕ} [Fact p.Prime] [NeZero p] {W : prime_measure_space_2 p} [W.IsDense]

theorem exists_uniform_weight_power_bound {m n : ℕ} {x : ReductionCompatible W m} (hx : EquivariantFiltrationAssignment x) (hle : Le x (witt_lift_matrix_condition W)) {E : characteristic_locus → ZMod (p ^ m)}
    (hE : siegel_uniformization_1 E)
    (hm : m ≤ n) {t : ℝ} (ht : 0 ≤ t) (hn : n * Real.log p ≤ t ^ 2) : isi_100 (x E) ≤ t := by
  refine (integral_le_sqrt_log_card hx hle hE).trans ?_
  rw [ZMod.card, Nat.cast_pow, Real.log_pow]
  have lp := Real.log_nonneg (by exact_mod_cast (Fact.out : p.Prime).one_lt.le : (1 : ℝ) ≤ p)
  have : (m : ℝ) * Real.log p ≤ t ^ 2 :=
    (mul_le_mul_of_nonneg_right (by exact_mod_cast hm) lp).trans hn
  exact (Real.sqrt_le_sqrt this).trans_eq (Real.sqrt_sq ht)

end scaled_measure_domination
open scaled_measure_domination

theorem scaled_measure_domination_holds : scaled_measure_domination := by
  intro p _ _ W _ n j l ρ t J η η' D L hN hη complex_coordinates hρ he hj
  have hp := hN.place_mul_norm_pow_le_one
  obtain ⟨O, hG', -, -⟩ := L.step j
  have hG := L.good j
  have hx₀ : O.Lift (l : ℝ).toNNReal ((exists_group_factorization η' l).indicator fun _ => (l : ℝ).toNNReal)
      fun E => (l : ℝ).toNNReal • L.G (j + 1) E := by
    have := hG'.smul complex_coordinates hG (l : ℝ).toNNReal
    convert this using 1
    · simp
    · funext μ
      by_cases hμ : μ ∈ exists_group_factorization η' l <;> simp [window_indicator, hμ]
  obtain ⟨q, hq, h_loc_11894⟩ := prime_model_lift_estimate (S := exists_group_factorization η' l) O complex_coordinates hG hη (by exact measurableSet_Ioo) hx₀
  have hx : O.Lift l ((exists_group_factorization η' l).indicator fun _ => l) fun E => l • L.G (j + 1) E := by
    simpa only [Real.toNNReal_coe] using hx₀
  simp only [Real.toNNReal_coe] at h_loc_11894
  have h_loc_17569 : (1 : ℝ) ≤ ρ := by exact_mod_cast hρ
  have ht : 0 ≤ t := by linarith [hN.exists_uniform_residue_bound.2.1]
  have mono : Le (fun E => l • L.G (j + 1) E) fun E => ρ • q E := by
    refine hx.mono complex_coordinates hG (hq.smul complex_coordinates hG ρ) ?_ fun μ _ => ?_
    · have e0 := hη.eta_pos
      have hi₀ : 0 ≤ specialize_at_vanishing_parameter η l := by rw [specialize_at_vanishing_parameter]; nlinarith [l.2]
      rw [← NNReal.coe_le_coe, NNReal.coe_mul, RationalSymplecticTransport, Real.coe_toNNReal _ hi₀]
      have a : (l : ℝ) ≤ specialize_at_vanishing_parameter η l := by rw [specialize_at_vanishing_parameter]; nlinarith [l.2]
      nlinarith
    · by_cases hμ : μ ∈ exists_group_factorization η' l
      · simp only [Set.indicator_of_mem hμ, Pi.smul_apply, smul_eq_mul]
        rw [← NNReal.coe_le_coe, NNReal.coe_mul]
        exact level_le_mul_degree l.2 h_loc_17569 he hμ
      · simp [Set.indicator_of_notMem hμ]
  have up := hG.lifted_filtration_properties complex_coordinates j.le_succ
  have hl := O.lift_smul_up complex_coordinates hG l
  have hy := O.lift_smul_up complex_coordinates hG (nonnegative_scale_3 η l)
  refine ⟨q, ⟨⟨hG'.equivariant_filtration_assignment_of_approx, hG.equivariant_filtration_assignment_of_approx, hq.equivariant_filtration_assignment_of_approx⟩, ⟨by simpa using hG'.le, hG.indicator_transform_le_smul complex_coordinates, hq.le⟩, ?_⟩, mono⟩
  intro Δ A₁ A₂ Z c hA hi hc
  obtain ⟨-, h_loc_22076, -⟩ := uniform_pair_iff.1 hA
  have shift : ScaledFiltrationCompatibility.reduction_relation (fun E => l • L.G (j + 1) E) (fun E => l • (L.G j).up (j + 1) E) :=
    fun _ _ hL => hx.shift complex_coordinates hG le_rfl hL
  have h_loc_5602 : ScaledFiltrationCompatibility.reduction_relation q (fun E => nonnegative_scale_3 η l • (L.G j).up (j + 1) E) :=
    fun _ _ hL => hq.shift complex_coordinates hG le_rfl hL
  have label : ∀ v, scaled_pair_sum (fun E => l • L.G (j + 1) E) (fun E => l • (L.G j).up (j + 1) E) A₁ A₂
      (ScaledFiltrationCompatibility.prime_ideal_extension_step p (polynomial_bound_by_sixth_power v)) = l • L.G (j + 1) (homogeneous_gluing_base_change A₁ A₂ (polynomial_bound_by_sixth_power v)) ⊞₂ l • (L.G j).up (j + 1) A₂ :=
    fun v => shift.scaled_pair_sum_step hA _
  have log_height_ratio_le : ScaledFiltrationCompatibility.prime_ideal_extension_step p 6 = ((6 : ZMod p) : OnePoint (ZMod p)) := by simp [ScaledFiltrationCompatibility.prime_ideal_extension_step]
  have hu := ScaledFiltrationCompatibility.periodic_family_of_injective_residues label 6
  have ext := (ScaledFiltrationCompatibility.fin_three_cast_injective_1 (ScaledFiltrationCompatibility.small_residue_injective hp)).extend_apply c fun _ => 0
  have add : int_109 p (fun v => (polynomial_bound_by_sixth_power v : ℤ))
      (fun v => (l • L.G (j + 1) (homogeneous_gluing_base_change A₁ A₂ (polynomial_bound_by_sixth_power v)) ⊞₂ l • (L.G j).up (j + 1) A₂) ⊞₂ c v) 6 =
      int_109 p (fun v => (polynomial_bound_by_sixth_power v : ℤ)) (fun v =>
          l • L.G (j + 1) (homogeneous_gluing_base_change A₁ A₂ (polynomial_bound_by_sixth_power v)) ⊞₂ l • (L.G j).up (j + 1) A₂) 6 ⊞₂
        int_109 p (fun v => (polynomial_bound_by_sixth_power v : ℤ)) c 6 := by
    rw [ScaledFiltrationCompatibility.periodic_family_of_injective_residues (w := fun v => _ ⊞₂ _) fun v => congrArg₂ (· ⊞₂ ·) (label v) (ext v),
        ScaledFiltrationCompatibility.periodic_family_of_injective_residues ext]
    refine (hx.scaled_pair_sum_of_lift complex_coordinates hG hA _ hi _ (fun v wed_100 => ?_) _).trans
        (congrArg (· ⊞₂ _) hu.symm)
    obtain ⟨i, rfl⟩ : ∃ i, ScaledFiltrationCompatibility.prime_ideal_extension_step p (polynomial_bound_by_sixth_power i) = v := by simpa [ScaledFiltrationCompatibility.filtration_data_of_injective_cast] using wed_100
    exact (ext i).symm ▸ hc i
  set U := int_109 p (fun v => (polynomial_bound_by_sixth_power v : ℤ))
    (fun v => l • L.G (j + 1) (homogeneous_gluing_base_change A₁ A₂ (polynomial_bound_by_sixth_power v)) ⊞₂ l • (L.G j).up (j + 1) A₂) 6
  have h_loc_16620 : mat_100 W (nonnegative_scale_1 η l) U = q (homogeneous_gluing_base_change A₁ A₂ 6) ⊞₂ nonnegative_scale_3 η l • (L.G j).up (j + 1) A₂ := by
    have abv_100 : mat_100 W (nonnegative_scale_1 η l) (real_place_factor p (projective_residues p) (scaled_pair_sum (fun E => l • L.G (j + 1) E)
        (fun E => l • (L.G j).up (j + 1) E) A₁ A₂) ((6 : ZMod p) : OnePoint (ZMod p))) =
        scaled_pair_sum q (fun E => nonnegative_scale_3 η l • (L.G j).up (j + 1) E) A₁ A₂ ((6 : ZMod p) : OnePoint (ZMod p)) :=
                h_loc_11894 A₁ A₂ hA
    rw [← log_height_ratio_le, ← ScaledFiltrationCompatibility.marked_residues_eq_projective_residues, ← hu, h_loc_5602.scaled_pair_sum_step hA] at abv_100
    exact abv_100
  obtain ⟨h_loc_24651, -, iL⟩ := uniform_pair_iff.1 (uniformization_shear_3 hA 6)
  have quadratic_forms_eq_sum_embeddings : mem_polar_cone_1 (mat_100 W (nonnegative_scale_1 η l) U) := h_loc_16620 ▸
    (indep_sum_polar_properties iL (hq.equivariant_filtration_assignment_of_approx.preserved_under_nonneg_shift _ h_loc_24651) (hq.equivariant_filtration_assignment_of_approx.eqv.exists_base_coordinates_of_galois_stable_line h_loc_24651) (hy.equivariant_filtration_assignment_of_approx.eqv.exists_base_coordinates_of_galois_stable_line h_loc_22076)).2 (hy.equivariant_filtration_assignment_of_approx.preserved_under_nonneg_shift _ h_loc_22076)
  have number_field_pair_height : mem_polar_cone_1 U := by
    have := (hx.residue_measure_average_identity complex_coordinates hG hA (projective_residues p) (PrimeIndexedMeasures.card_residue_set_eq_three complex_coordinates).ge
        (PrimeIndexedMeasures.six_not_mem_projective_residues complex_coordinates)).2 0
    rw [hu, ScaledFiltrationCompatibility.marked_residues_eq_projective_residues, log_height_ratio_le]
    simpa using this
  have variable_mem_family : ∀ v : Fin 3, bou_100 (exi_114 A₁ A₂)
      (l • L.G (j + 1) (homogeneous_gluing_base_change A₁ A₂ (polynomial_bound_by_sixth_power v)) ⊞₂ l • (L.G j).up (j + 1) A₂) :=
    fun v => exists_uniform_witt_bound_1 ((hx.equivariant_filtration_assignment_of_approx.eqv.exists_base_coordinates_of_galois_stable_line (uniform_pair_iff.1 (uniformization_shear_3 hA _)).1).mono
      (observable_relation_glue (ModularMeasure_3.observable_relation_prime_power_zero_one _ _) (ModularMeasure_3.coordinate_pair_relation _ _) _))
      ((hl.equivariant_filtration_assignment_of_approx.eqv.exists_base_coordinates_of_galois_stable_line h_loc_22076).mono (ModularMeasure_3.coordinate_pair_relation _ _))
  have box := polar_transform_dist_bound hA hi (bounded_interpolate_at_int (int_cast_injective_of_seven_le hp) variable_mem_family 6) (bounded_interpolate_at_int (int_cast_injective_of_seven_le hp) hc 6) (nonnegative_scale_1 η l) number_field_pair_height quadratic_forms_eq_sum_embeddings
  dsimp only [weighted_triple_value]
  rw [add, ← h_loc_16620]
  refine box.trans (mul_le_mul_of_nonneg_right ?_ (matrix_norm_nonneg _))
  have lt : ∀ v : Fin 3, isi_100 (l • L.G (j + 1) (homogeneous_gluing_base_change A₁ A₂ (polynomial_bound_by_sixth_power v)) ⊞₂ l • (L.G j).up (j + 1) A₂) ≤
      2 * l * t := by
    intro v
    have a := exists_uniform_weight_power_bound hG'.equivariant_filtration_assignment_of_approx (by simpa using hG'.le)
        (uniform_pair_iff.1 (uniformization_shear_3 hA (polynomial_bound_by_sixth_power v))).1 hj ht hN.exists_uniform_residue_bound.1
    have b := exists_uniform_weight_power_bound up.1 up.2.2.1 h_loc_22076 hj ht hN.exists_uniform_residue_bound.1
    refine (uniformization_weighted_bound _ _).trans ?_
    rw [gauss_valuation_smul, gauss_valuation_smul]
    nlinarith [l.2]
  have h_le_2170 : isi_100 U ≤ 6 * l * t := by
    refine (filtration_bound_le_sum p (int_cast_injective_of_seven_le hp) _ 6).trans ?_
    refine (Finset.sum_le_sum fun v _ => lt v).trans_eq ?_
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring
  have lp := Real.log_nonneg (by exact_mod_cast (Fact.out : p.Prime).one_lt.le : (1 : ℝ) ≤ p)
  have hH : √(H (exi_114 A₁ A₂)) ≤ 3 / 2 * t := by
    rw [hA.H, Fintype.card_prod, ZMod.card, Nat.cast_mul, Nat.cast_pow,
      Real.log_mul (by positivity) (by positivity), Real.log_pow]
    have hj' : ((j + 1 : ℕ) : ℝ) ≤ n := by exact_mod_cast hj
    have : ((j + 1 : ℕ) : ℝ) * Real.log p ≤ t ^ 2 :=
        (mul_le_mul_of_nonneg_right hj' lp).trans hN.exists_uniform_residue_bound.1
    refine (Real.sqrt_le_sqrt (by nlinarith : _ ≤ (3 / 2 * t) ^ 2)).trans_eq
        (Real.sqrt_sq (by positivity))
  have hθ : (nonnegative_scale_1 η l : ℝ) ≤ 2 * l := by exact_mod_cast hN.le.1
  have h_loc_10907 := mul_le_mul hθ hH (Real.sqrt_nonneg _) (by positivity)
  nlinarith
