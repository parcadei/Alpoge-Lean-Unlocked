module

public import P.EvalSumElimEqAlgebraMapMul_M09839
public import P.FiniteMeasureScaleBounds_M03453
public import P.NonnegativeBoundProfile_M19487
import P.ScaleParameterLowerBounds_M69197
import P.PrimeMeasureLiftBound_M72663
import P.PairingResidueWeights_M05742
import P.NonnegativeFamilyBoundSmul_M33010
import P.ConcatenateIntervalsBound_M72443
import P.UniformizationRowSum_M01645
import P.PrimePowerLiftConditionReindex_M74183

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace ExtendedRiemannHypothesis_1.CutOutInWeight_1.PrimeResidueSelection

open com_125 Ari_102 Ari_102.PrimeLocalAnalysis MetricCone ExtendedRiemannHypothesis_1.FiniteIndexData ExtendedRiemannHypothesis_1.PrimeMeasureTheory ExtendedRiemannHypothesis_1.CutOutInWeight_1 ExtendedRiemannHypothesis_1.CutOutInWeight_1.reindex_root_certificate ExtendedRiemannHypothesis_1.PrimePolynomialMeasure

private theorem exists_fiber_coordinate (p : ℕ) [NeZero p] (u : OnePoint (ZMod p)) : ∃ s : marked_geometric_fiber, s.exists_multiple_of_eigenvalue_mem p = u := by
  induction u using OnePoint.rec with
  | infty => exact ⟨none, rfl⟩
  | coe x => exact ⟨some ((x.val : ℕ) : ℤ), by simp [marked_geometric_fiber.exists_multiple_of_eigenvalue_mem]⟩

private theorem marked_fiber_images_ne {p : ℕ} (hp : 7 ≤ p) {x y : ℤ} (h0 : y - x ≠ 0) (h7 : |y - x| < 7) :
    marked_geometric_fiber.exists_multiple_of_eigenvalue_mem p (some x) ≠ marked_geometric_fiber.exists_multiple_of_eigenvalue_mem p (some y) := by
  intro h
  have h' : ((x : ZMod p) : OnePoint (ZMod p)) = ((y : ZMod p) : OnePoint (ZMod p)) := h
  have hd := (ZMod.intCast_eq_intCast_iff_dvd_sub x y p).1 (OnePoint.coe_injective h')
  have hle := Int.le_of_dvd (abs_pos.2 h0) ((dvd_abs _ _).2 hd)
  have : (7 : ℤ) ≤ p := by exact_mod_cast hp
  linarith

private theorem projective_residue_fiber {p : ℕ} (hp : 7 ≤ p) :
    Function.Injective fun v : Fin 3 => marked_geometric_fiber.exists_multiple_of_eigenvalue_mem p (some (projective_residue_finset v)) := by
  intro a b hab
  have eval2_smul_of_is_homogeneous : ∀ a b : Fin 3, |projective_residue_finset b - projective_residue_finset a| < 7 := by decide
  have hinj : ∀ a b : Fin 3, projective_residue_finset b - projective_residue_finset a = 0 → a = b := by decide
  by_contra eva_108
  exact marked_fiber_images_ne hp (fun h => eva_108 (hinj a b h)) (eval2_smul_of_is_homogeneous a b) hab

private theorem marked_fiber_observable_apply {w : com_125.FlatUltrafilterModel} {m n : ℕ} (P : Nat.Primes) (hP : 7 ≤ (P : ℕ)) (a : Unit → SignOrderData m)
    (E : characteristic_locus → Unit × Fin (m + 1) → ZMod ((P : ℕ) ^ n)) (v : marked_geometric_fiber) :
    complex_period_condition.marked_fiber_observable (w := w) P n a E v = optional_residue_weight (w.sys P hP) n (a ()) (fun o l => E o ((), l)) v := by
  unfold complex_period_condition.marked_fiber_observable
  rw [dif_pos hP, Finset.univ_unique]
  exact finset_sum_character_singleton _ _

private theorem transform_root_certificate_coordinates {h η β : ℝ} {r : ℕ} {k₀ : ℤ} (hr : 1 ≤ r) (i : ℕ) :
    complex_period_condition.sign_order_of_weights (2 * r : ℝ≥0) (fun b : Unit × Fin (coordinates_of_weight_operator β r + 1) => preserves_sum_symplectic_forms h η β r k₀ i (b.2 : ℕ)) () =
      DiscreteScaleBounds.sign_order_of_bounds (coordinates_of_weight_operator β r) ((transform_root_certificate h η β r k₀ (matrix_family_prime_weight_condition.root_enumeration_certificate_at_scale_1 r η k₀ i)).concatenate_intervals h η)
        ((coordinate_field_const h η β r k₀ (matrix_family_prime_weight_condition.root_enumeration_certificate_at_scale_1 r η k₀ i)).concatenate_intervals h η) := by
  funext l j μ
  have hr0 : (0 : ℝ≥0) < r := by exact_mod_cast hr
  have hpos : (((coordinates_of_weight_operator β r - (l : ℕ) : ℕ) : ℝ≥0) + 2 * r) ≠ 0 :=
    (add_pos_of_nonneg_of_pos (by positivity) (by positivity)).ne'
  simp only [complex_period_condition.sign_order_of_weights, preserves_sum_symplectic_forms, root_certificate_at, RootEnumerationCertificate.concatenate_intervals, DiscreteScaleBounds.sign_order_of_bounds, Pi.smul_apply, smul_eq_mul]
  split_ifs
  · field_simp
  · simp

private theorem nonnegative_family_of_degree_le {m n : ℕ} {b : ℕ → ℝ → ℝ≥0} (hb : com_125.nonnegative_function_family_bound m b) (hmn : m ≤ n) :
    com_125.nonnegative_function_family_bound n b :=
  ⟨hb.1, hb.2.1, hb.2.2.1, fun k hk => hb.2.2.2 k (le_trans hmn hk)⟩

theorem finite_measure_scale_estimate_3 : ∃ c : ℕ, ∀ {w : com_125.FlatUltrafilterModel} {sc : RationalUltrascale} {h η β : ℝ} {r : ℕ} {Φ : Type} [Fintype Φ]
    [DecidableEq Φ] {k₀ : ℤ} {Θ z lo U h_arg_10194 US zc : ℝ},
    FiniteScaleParameters h η β r k₀ → FiniteMeasureScaleBounds c Θ w sc h η β r Φ k₀ z lo U h_arg_10194 US zc 0 0 0 0 0 →
    ∀ P ∈ sc.ω.S, ∀ i : ℕ, ∃ (h7 : 7 ≤ (P : ℕ)) (L : Non_100 (P : ℕ) sc.n) (B : Set ℝ)
      (N : Finset (OnePoint (ZMod (P : ℕ)))) (ℓ : OnePoint (ZMod (P : ℕ)) → marked_geometric_fiber) (s : marked_geometric_fiber),
      1 ≤ sc.n ∧ coordinates_of_weight_operator β r < (P : ℕ) ∧ N.card = 3 ∧ (∀ v, (ℓ v).exists_multiple_of_eigenvalue_mem (P : ℕ) = v) ∧ profile_set_condition L B ∧
      ∀ E : characteristic_locus → Unit × Fin (coordinates_of_weight_operator β r + 1) → ZMod ((P : ℕ) ^ sc.n), siegel_uniformization_1 E →
        residue_weight_element h η β r k₀ w sc.n i P E = (((3 : ℕ) : ℝ≥0) * mem_103 h β r)⁻¹ •
          marked_projective_value (w.sys P h7) L (coordinates_of_weight_operator β r) N ℓ (fun _ => 0) (fun o l => E o ((), l)) s := by
  classical
  obtain ⟨c, hc⟩ := UniformWeightBounds.scale_parameter_lower_bounds
  refine ⟨c, ?_⟩
  intro w sc h η β r Φ inst1 inst2 k₀ Θ z lo U h_arg_10194 US zc hN h_le_8075 P hP i
  obtain ⟨h_le_3419, h_loc_1238, h_loc_18809, h_loc_13194, -⟩ := hc hN h_le_8075 P hP
  have h_le_1176 : 7 ≤ (P : ℕ) := sc.ω.seven_le_mem P hP
  haveI : Fact (P : ℕ).Prime := ⟨P.prop⟩
  haveI : NeZero (P : ℕ) := ⟨P.prop.ne_zero⟩
  have hrn : r ≤ sc.n := h_le_8075.r_le
  obtain ⟨L, h_le_3234, -, h_le_986, h_ne_zero_1086, hLc, h_le_2504, -⟩ :=
    scale_window_subset hN (p := (P : ℕ)) (n := sc.n) h_le_3419 h_loc_1238 hrn le_rfl h_loc_18809 i
  have h_le_5827 : 1 ≤ scale_threshold β r := by unfold scale_threshold; have := hN.one_le_rank; omega
  have hρ : (0 : ℝ) < (scale_threshold β r : ℝ) := by exact_mod_cast h_le_5827
  have h_loc_11090 : 0 < scale_by_seven_fifths h := by unfold scale_by_seven_fifths; have := hN.h_pos; positivity
  have coefficient_norm_4 : L.a = mem_103 h β r * ((scale_threshold β r : ℕ) : ℝ≥0)⁻¹ := by
    apply NNReal.eq
    rw [NNReal.coe_mul, NNReal.coe_inv, NNReal.coe_natCast, mem_103,
      Real.coe_toNNReal _ (mul_nonneg h_loc_11090.le hρ.le), h_le_3234]
    field_simp
  let N : Finset (OnePoint (ZMod (P : ℕ))) :=
    Finset.univ.image fun v : Fin 3 => marked_geometric_fiber.exists_multiple_of_eigenvalue_mem (P : ℕ) (some (projective_residue_finset v))
  let ℓ : OnePoint (ZMod (P : ℕ)) → marked_geometric_fiber := fun u =>
    if hu : ∃ v : Fin 3, marked_geometric_fiber.exists_multiple_of_eigenvalue_mem (P : ℕ) (some (projective_residue_finset v)) = u then some (projective_residue_finset hu.choose)
    else (exists_fiber_coordinate (P : ℕ) u).choose
  have hℓ : ∀ u, (ℓ u).exists_multiple_of_eigenvalue_mem (P : ℕ) = u := by
    intro u
    simp only [ℓ]
    split_ifs with hu
    · exact hu.choose_spec
    · exact (exists_fiber_coordinate (P : ℕ) u).choose_spec
  have hNcard : N.card = 3 := by
    simp only [N]
    rw [Finset.card_image_of_injective _ (projective_residue_fiber h_le_1176)]
    simp
  have h_loc_4168 : sign_order_condition_1 sc.n (DiscreteScaleBounds.sign_order_of_bounds (coordinates_of_weight_operator β r) L.b L.c) := fun l =>
    nonnegative_family_of_degree_le (DiscreteScaleBounds.ArithmeticMatrixMeasure.sign_order_family_bound L.nonnegative_family_bound_at_b L.nonnegative_family_bound_at_c l) (by rw [h_le_986]; exact hrn)
  refine ⟨h_le_1176, L, scale_window h η k₀, N, ℓ, some 0, sc.one_le_parameter, h_loc_13194, hNcard, hℓ, h_le_2504, fun E hE => ?_⟩
  have int_109 : siegel_uniformization_1 fun o l => E o ((), l) :=
    hE.comp (Ari_102.PrimeLocalAnalysis.uniform_fibers_of_equiv (Equiv.arrowCongr (Equiv.punitProd (Fin (coordinates_of_weight_operator β r + 1))) (Equiv.refl _)))
  have exists_ad_nilpotent_eigenvector_of_row_pairings : complex_period_condition.projective_reduction_1 (P : ℕ) (0, 1) = marked_geometric_fiber.exists_multiple_of_eigenvalue_mem (P : ℕ) (some 0) := by
    simp [complex_period_condition.projective_reduction_1, marked_geometric_fiber.exists_multiple_of_eigenvalue_mem]
  unfold residue_weight_element PrimePolynomialMeasure.marked_projective_value
  rw [exists_ad_nilpotent_eigenvector_of_row_pairings]
  refine congrArg (fun x => (((3 : ℕ) : ℝ≥0) * mem_103 h β r)⁻¹ • x) ?_
  refine PrimeMeasureEstimates_1.real_place_factor_congr_1 _ (fun u hu => ?_) _
  obtain ⟨v, -, rfl⟩ := Finset.mem_image.1 hu
  have hex : ∃ v' : Fin 3, marked_geometric_fiber.exists_multiple_of_eigenvalue_mem (P : ℕ) (some (projective_residue_finset v')) = marked_geometric_fiber.exists_multiple_of_eigenvalue_mem (P : ℕ) (some (projective_residue_finset v)) :=
    ⟨v, rfl⟩
  have h_ne_zero_144 : ℓ (marked_geometric_fiber.exists_multiple_of_eigenvalue_mem (P : ℕ) (some (projective_residue_finset v))) = some (projective_residue_finset hex.choose) := dif_pos hex
  simp only [complex_period_condition.extended_residue_parameter, MetricCone.box_zero_eq_top]
  rw [dif_pos hex, h_ne_zero_144, optional_residue_weight_smul (w.sys P h_le_1176) h_loc_4168 L.a int_109, marked_fiber_observable_apply P h_le_1176, transform_root_certificate_coordinates hN.one_le_rank,
    ← h_ne_zero_1086, ← hLc, coefficient_norm_4]

end ExtendedRiemannHypothesis_1.CutOutInWeight_1.PrimeResidueSelection
