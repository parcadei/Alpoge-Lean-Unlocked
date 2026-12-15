import Mathlib
import P.DifferentialHeightData_M94773
import P.CoefficientNormEstimate_M19542
import P.ExistsCommonPolynomialDenominator_M63649
import P.ToRealMul_M14486
import P.ToRealMul_M50828
import P.PolynomialContinuityConditionHolds_M11101
import P.PrescribedLocalFactors_M31547
import P.BinaryPolynomialRelations_M87296
import P.ArithmeticPolynomialEstimate_M06889
import P.ExistsBoundedCounterexampleCondition_M81826
import P.FiniteBoundedIntMvPolynomials_M61341

set_option autoImplicit false
namespace SiegelGeometry
open Matrix
attribute [local instance] LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra
variable {g : ℕ}

private lemma to_real_int_matrix (M : upper_half_plane_relation g ℤ) : toR (exists_derivation_over_algebraic_extension M) = real_matrix_of_int M := by
  ext i j; simp [toR, exists_derivation_over_algebraic_extension, real_matrix_of_int]

private lemma real_matrix_of_int_mul_3 (A B : upper_half_plane_relation g ℤ) : real_matrix_of_int (A * B) = real_matrix_of_int A * real_matrix_of_int B := by
  ext i j; simp [real_matrix_of_int, Matrix.mul_apply]

private lemma germ_value_mul (A B : upper_half_plane_relation g ℤ) : exists_derivation_over_algebraic_extension (A * B) = exists_derivation_over_algebraic_extension A * exists_derivation_over_algebraic_extension B := by
  ext i j; simp [exists_derivation_over_algebraic_extension, Matrix.mul_apply]

private lemma to_real_mul (A B : upper_half_plane_relation g ℚ) : toR (A * B) = toR A * toR B := by
  ext i j; simp [toR, Matrix.mul_apply]

private lemma real_matrix_of_int_one : real_matrix_of_int (1 : upper_half_plane_relation g ℤ) = 1 := by
  ext i j; simp [real_matrix_of_int, Matrix.one_apply]

private lemma extension_map_one : exists_derivation_over_algebraic_extension (1 : upper_half_plane_relation g ℤ) = 1 := by
  ext i j; simp [exists_derivation_over_algebraic_extension, Matrix.one_apply]

private lemma real_matrix_of_int_transpose (A : upper_half_plane_relation g ℤ) : real_matrix_of_int Aᵀ = (real_matrix_of_int A)ᵀ := by
  ext i j; simp [real_matrix_of_int]

private lemma real_matrix_of_int_symplectic : real_matrix_of_int (J (Fin g) ℤ) = J (Fin g) ℝ := by
  ext i j; rcases i with i | i <;> rcases j with j | j <;>
    simp [real_matrix_of_int, Matrix.J, Matrix.one_apply]

private lemma val_mul_inv_val (γ : GermExpressionBound g) : γ.1 * (γ⁻¹).1 = 1 := by
  exact congrArg Subtype.val (mul_inv_cancel γ)

private lemma inv_val_mul_val (γ : GermExpressionBound g) : (γ⁻¹).1 * γ.1 = 1 := by
  exact congrArg Subtype.val (inv_mul_cancel γ)

private lemma exists_positive_nat_smul_integral_lift (q : upper_half_plane_relation g ℚ) : ∃ (d : ℕ) (z : upper_half_plane_relation g ℤ), 0 < d ∧ exists_derivation_over_algebraic_extension z = (d : ℚ) • q := by
  classical
  let d : ℕ := ∏ p, ∏ r, (q p r).den
  have hd : 0 < d := Finset.prod_pos fun p _ => Finset.prod_pos fun r _ => (q p r).den_pos
  refine ⟨d, Matrix.of fun p r => ((d / (q p r).den : ℕ) : ℤ) * (q p r).num, hd, ?_⟩
  ext p r
  have hdvd : (q p r).den ∣ d := dvd_trans (Finset.dvd_prod_of_mem (fun r => (q p r).den) (Finset.mem_univ r))
    (Finset.dvd_prod_of_mem (fun p => ∏ r, (q p r).den) (Finset.mem_univ p))
  have hden : ((q p r).den : ℚ) ≠ 0 := by exact_mod_cast (q p r).den_ne_zero
  have hk : ((d / (q p r).den : ℕ) : ℚ) = (d : ℚ) / (q p r).den := Nat.cast_div hdvd hden
  simp only [exists_derivation_over_algebraic_extension, Matrix.map_apply, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul, Int.cast_mul,
    Int.cast_natCast, hk]
  rw [← Rat.mul_den_eq_num]
  field_simp

private lemma exists_integer_polynomial_span_multiple (𝔷 : Lie g) : ∃ F₀ : Finset (upper_half_plane_relation g ℤ), (∀ z ∈ F₀, real_matrix_of_int z ∈ derivation_residue_set 𝔷) ∧
    derivation_residue_set 𝔷 ≤ Submodule.span ℝ (real_matrix_of_int '' (F₀ : Set (upper_half_plane_relation g ℤ))) := by
  classical
  let S : Set (upper_half_plane_relation g ℤ) := {z | exists_derivation_over_algebraic_extension z ∈ 𝔷}
  have hle : derivation_residue_set 𝔷 ≤ Submodule.span ℝ (real_matrix_of_int '' S) := by
    refine Submodule.span_le.2 ?_
    rintro _ ⟨q, hq, rfl⟩
    obtain ⟨d, z, hd, hz⟩ := exists_positive_nat_smul_integral_lift q
    have h_mem_158 : z ∈ S := by
      show exists_derivation_over_algebraic_extension z ∈ 𝔷
      rw [hz]; exact 𝔷.smul_mem _ hq
    have hdR : (d : ℝ) ≠ 0 := by positivity
    have : real_matrix_of_int z = (d : ℝ) • toR q := by
      rw [← to_real_int_matrix, hz]; ext i j; simp [toR]
    have h2 : toR q = (d : ℝ)⁻¹ • real_matrix_of_int z := by rw [this, smul_smul, inv_mul_cancel₀ hdR, one_smul]
    show toR q ∈ _
    rw [h2]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨z, h_mem_158, rfl⟩)
  have hfg : (Submodule.span ℝ (real_matrix_of_int '' S)).FG := IsNoetherian.noetherian _
  obtain ⟨s', h_mem_2214, h_loc_13658⟩ := (Submodule.fg_span_iff_fg_span_finset_subset _).1 hfg
  obtain ⟨F₀, h_arg_725, h_arg_13416⟩ := Finset.subset_set_image_iff.1 h_mem_2214
  refine ⟨F₀, fun z hz => ?_, ?_⟩
  · rw [← to_real_int_matrix]; exact Submodule.subset_span ⟨exists_derivation_over_algebraic_extension z, h_arg_725 hz, rfl⟩
  · rw [← Finset.coe_image, h_arg_13416, ← h_loc_13658]; exact hle


private lemma symplectic_mul_eq_inv_transpose (γ : GermExpressionBound g) :
    J (Fin g) ℝ * real_matrix_of_int γ.1 = (real_matrix_of_int (γ⁻¹).1)ᵀ * J (Fin g) ℝ := by
  have hT : γ.1ᵀ * J (Fin g) ℤ * γ.1 = J (Fin g) ℤ := by
    exact SymplecticGroup.mem_iff'.1 γ.2
  have hR : (real_matrix_of_int γ.1)ᵀ * J (Fin g) ℝ * real_matrix_of_int γ.1 = J (Fin g) ℝ := by
    have := congrArg real_matrix_of_int hT
    simpa only [real_matrix_of_int_mul_3, real_matrix_of_int_transpose, real_matrix_of_int_symplectic] using this
  have hGH : real_matrix_of_int γ.1 * real_matrix_of_int (γ⁻¹).1 = 1 := by rw [← real_matrix_of_int_mul_3, val_mul_inv_val, real_matrix_of_int_one]
  calc J (Fin g) ℝ * real_matrix_of_int γ.1 = (real_matrix_of_int γ.1 * real_matrix_of_int (γ⁻¹).1)ᵀ * J (Fin g) ℝ * real_matrix_of_int γ.1 := by
        rw [hGH, transpose_one, Matrix.one_mul]
    _ = (real_matrix_of_int (γ⁻¹).1)ᵀ * ((real_matrix_of_int γ.1)ᵀ * J (Fin g) ℝ * real_matrix_of_int γ.1) := by
        rw [transpose_mul]; simp only [Matrix.mul_assoc]
    _ = _ := by rw [hR]

private lemma gram_matrix_transform_inverse (γ : GermExpressionBound g) (τ : WittCoordinateLift g) (hτ : τ ∈ exi_130 g) :
    complex_of_rooted_direction_system (arithmeticAction_1 γ.1 τ) = real_matrix_of_int γ.1 * complex_of_rooted_direction_system τ * real_matrix_of_int (γ⁻¹).1 ∧
      finite_type_of_open_fiber_point (arithmeticAction_1 γ.1 τ) = (real_matrix_of_int (γ⁻¹).1)ᵀ * finite_type_of_open_fiber_point τ * real_matrix_of_int (γ⁻¹).1 := by
  obtain ⟨hact, commuting_matrix_polynomial_relation, -, hQ⟩ := nondegenerate_matrix_conditions_hold g
  have hα := (commuting_matrix_polynomial_relation γ).1
  have hcx : complex_of_rooted_direction_system (arithmeticAction_1 γ.1 τ) = real_matrix_of_int γ.1 * complex_of_rooted_direction_system τ * real_matrix_of_int (γ⁻¹).1 := by
    rw [hact, ((hQ _ hα).2 τ hτ).2.1, to_real_int_matrix,
      Matrix.inv_eq_right_inv (by rw [← real_matrix_of_int_mul_3, val_mul_inv_val, real_matrix_of_int_one])]
  refine ⟨hcx, ?_⟩
  rw [finite_type_of_open_fiber_point, finite_type_of_open_fiber_point, hcx, ← Matrix.mul_assoc, ← Matrix.mul_assoc, symplectic_mul_eq_inv_transpose]
  simp only [Matrix.mul_assoc, Matrix.mul_neg, Matrix.neg_mul]

private lemma invariant_matrix_of_lie_action (G H Q Z : upper_half_plane_relation g ℝ) (hHG : H * G = 1) :
    ((G * Z * H)ᵀ * (Hᵀ * Q * H) * (G * Z * H) * (G * Q⁻¹ * Gᵀ)).trace =
      (Z * (Q⁻¹ * Zᵀ * Q)).trace := by
  have hT : Gᵀ * Hᵀ = 1 := by rw [← transpose_mul, hHG, transpose_one]
  have hT' : ∀ X : upper_half_plane_relation g ℝ, Gᵀ * (Hᵀ * X) = X := fun X => by rw [← Matrix.mul_assoc, hT, Matrix.one_mul]
  have h_loc_3050 : ∀ X : upper_half_plane_relation g ℝ, H * (G * X) = X := fun X => by rw [← Matrix.mul_assoc, hHG, Matrix.one_mul]
  simp only [transpose_mul, Matrix.mul_assoc, hT', h_loc_3050]
  rw [Matrix.trace_mul_comm]
  simp only [Matrix.mul_assoc, hT, Matrix.mul_one]
  rw [show Zᵀ * (Q * (Z * Q⁻¹)) = (Zᵀ * Q) * (Z * Q⁻¹) by simp only [Matrix.mul_assoc],
    Matrix.trace_mul_comm]
  simp only [Matrix.mul_assoc]

private lemma conjugate_transpose_identity (G H Q Z : upper_half_plane_relation g ℝ) (hHG : H * G = 1) :
    G * Q⁻¹ * Gᵀ * (G * Z * H)ᵀ * (Hᵀ * Q * H) = G * (Q⁻¹ * Zᵀ * Q) * H := by
  have hT : Gᵀ * Hᵀ = 1 := by rw [← transpose_mul, hHG, transpose_one]
  have hT' : ∀ X : upper_half_plane_relation g ℝ, Gᵀ * (Hᵀ * X) = X := fun X => by rw [← Matrix.mul_assoc, hT, Matrix.one_mul]
  simp only [transpose_mul, Matrix.mul_assoc, hT']

theorem multivariate_polynomial_condition_holds_4 : multivariate_polynomial_data_condition := by
  intro g c 𝔩 τ₀ hc hN
  classical
  have h_loc_6163 : τ₀ ∈ exi_130 g := hN.1
  obtain ⟨-, -, ⟨N, h_loc_2886⟩, -, ⟨A₀, hA₀, hcomm⟩, -⟩ := lie_trace_nondegenerate g 𝔩 τ₀ hN
  obtain ⟨-, -, -, h_le_3210, -⟩ := exponential_coordinate_list_holds g
  obtain ⟨𝔷, -, h_arg_405⟩ := h_le_3210 (𝔩 : Set (upper_half_plane_relation g ℚ))
  obtain ⟨F₀, h_arg_11498, h_arg_9868⟩ := exists_integer_polynomial_span_multiple 𝔷
  have h_mem_818 : ∀ B ∈ 𝔩, toR B ∈ derivation_residue_set 𝔩 := fun B hB => Submodule.subset_span ⟨B, hB, rfl⟩
  have h_loc_24000 : ∀ Y : upper_half_plane_relation g ℝ, (∀ B ∈ 𝔩, Y * toR B = toR B * Y) →
      ∃ b : (↑(F₀ : Set (upper_half_plane_relation g ℤ))) → ℝ, ∑ i, b i • real_matrix_of_int i.1 = Y := fun Y hY =>
    (Fintype.mem_span_image_iff_exists_fun ℝ).1 (h_arg_9868 ((h_arg_405 Y).2 hY))
  have h_mem_2242 : ∀ z ∈ F₀, ∀ B ∈ 𝔩, real_matrix_of_int z * toR B = toR B * real_matrix_of_int z := fun z hz =>
    (h_arg_405 _).1 (h_arg_11498 z hz)
  obtain ⟨a, ha⟩ := h_loc_24000 (complex_of_rooted_direction_system τ₀ - A₀) fun B hB => (hcomm _ (h_mem_818 B hB)).1
  let adj : upper_half_plane_relation g ℤ → upper_half_plane_relation g ℝ := fun z => (finite_type_of_open_fiber_point τ₀)⁻¹ * (real_matrix_of_int z)ᵀ * finite_type_of_open_fiber_point τ₀
  let ν : ℝ := 1 + ∑ z ∈ F₀, |(real_matrix_of_int z * adj z).trace|
  have hν : 0 < ν := by positivity
  have h_le_4598 : ∀ z ∈ F₀, (real_matrix_of_int z * adj z).trace ≤ ν := fun z hz =>
    (le_abs_self _).trans ((Finset.single_le_sum (f := fun z => |(real_matrix_of_int z * adj z).trace|)
      (fun _ _ => abs_nonneg _) hz).trans (le_add_of_nonneg_left zero_le_one))
  obtain ⟨c', hc', integral_polynomial_data_1⟩ := binary_polynomial_relations g c hc
  obtain ⟨C, hC⟩ := arithmetic_polynomial_estimate (power_series_order_ideal g) c' hc'
  let K : ℤ := ⌈C * ν⌉
  let E : Set ((↑(F₀ : Set (upper_half_plane_relation g ℤ))) → upper_half_plane_relation g ℤ) :=
    Set.pi Set.univ fun _ => {M | ∀ p q, M p q ∈ Set.Icc (-K) K}
  have hE : E.Finite := by
    refine Set.Finite.pi fun _ => ?_
    exact (Set.Finite.pi (t := fun _ : power_series_order_ideal g => Set.pi Set.univ fun _ : power_series_order_ideal g => Set.Icc (-K) K)
      fun _ => Set.Finite.pi fun _ => Set.finite_Icc _ _).subset fun M hM p _ q _ => hM p q
  let CompatibleLieCongruences : ((↑(F₀ : Set (upper_half_plane_relation g ℤ))) → upper_half_plane_relation g ℤ) → upper_half_plane_relation g ℝ := fun e => ∑ i, a i • real_matrix_of_int (e i)
  let valuation_scalar : Lie g × upper_half_plane_relation g ℝ → Set (WittCoordinateLift g) := fun p => {σ ∈ exi_130 g | complex_of_rooted_direction_system σ - p.2 ∈ derivation_residue_set p.1}
  refine (((multivariate_polynomial_hypothesis_holds g c N hc).prod (hE.image CompatibleLieCongruences)).image valuation_scalar).subset ?_
  rintro _ ⟨⟨γ, rfl⟩, _, ⟨τ, h_loc_22393, rfl⟩, hσ⟩
  have hτ : τ ∈ exi_130 g := h_loc_22393.1
  obtain ⟨hact, commuting_matrix_polynomial_relation, -, -⟩ := nondegenerate_matrix_conditions_hold g
  have hα : exists_derivation_over_algebraic_extension γ.1 ∈ symplecticGroup (Fin g) ℚ := (commuting_matrix_polynomial_relation γ).1
  have hGH : real_matrix_of_int γ.1 * real_matrix_of_int (γ⁻¹).1 = 1 := by rw [← real_matrix_of_int_mul_3, val_mul_inv_val, real_matrix_of_int_one]
  have hHG : real_matrix_of_int (γ⁻¹).1 * real_matrix_of_int γ.1 = 1 := by rw [← real_matrix_of_int_mul_3, inv_val_mul_val, real_matrix_of_int_one]
  have h_loc_15071 : (exists_derivation_over_algebraic_extension γ.1)⁻¹ = exists_derivation_over_algebraic_extension (γ⁻¹).1 :=
    Matrix.inv_eq_right_inv (by rw [← germ_value_mul, val_mul_inv_val, extension_map_one])
  obtain ⟨h_arg_11004, -, h_arg_12840⟩ := continuous_polynomial_condition_holds_1 g (exists_derivation_over_algebraic_extension γ.1) hα
  obtain ⟨h_arg_6425, h_mem_803⟩ := h_arg_11004 𝔩
  obtain ⟨-, h_arg_8337, h_arg_12092⟩ := h_arg_12840 𝔩 h_arg_6425 h_mem_803
  have hconj : ∀ Y ∈ derivation_residue_set 𝔩, real_matrix_of_int γ.1 * Y * real_matrix_of_int (γ⁻¹).1 ∈ derivation_residue_set h_arg_6425 := by
    intro Y hY
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hY
    · rintro _ ⟨B, hB, rfl⟩
      have h1 : exists_derivation_over_algebraic_extension γ.1 * B * (exists_derivation_over_algebraic_extension γ.1)⁻¹ ∈ h_arg_6425 := (h_mem_803 B).1 hB
      have h2 : toR (exists_derivation_over_algebraic_extension γ.1 * B * (exists_derivation_over_algebraic_extension γ.1)⁻¹) = real_matrix_of_int γ.1 * toR B * real_matrix_of_int (γ⁻¹).1 := by
        rw [to_real_mul, to_real_mul, h_loc_15071, to_real_int_matrix, to_real_int_matrix]
      show real_matrix_of_int γ.1 * toR B * real_matrix_of_int (γ⁻¹).1 ∈ derivation_residue_set h_arg_6425
      rw [← h2]
      exact Submodule.subset_span ⟨_, h1, rfl⟩
    · simp
    · intro x y _ _ hx hy
      rw [Matrix.mul_add, Matrix.add_mul]
      exact add_mem hx hy
    · intro r x _ hx
      rw [Matrix.mul_smul, Matrix.smul_mul]
      exact Submodule.smul_mem _ r hx
  have h_loc_21257 : lie_subspace_compatible 𝔩 τ := ((polynomial_continuity_condition_holds_3 g 𝔩 τ₀ hN).2.1 τ h_loc_22393).1
  obtain ⟨-, h_arg_12621⟩ := gram_matrix_transform_inverse γ τ hτ
  have dif_105 : (finite_type_of_open_fiber_point τ).det = 1 := ((coefficient_norm_estimate g).1 τ hτ).2.2.2.1
  have h_loc_14689 : (finite_type_of_open_fiber_point τ)⁻¹ * finite_type_of_open_fiber_point τ = 1 := Matrix.nonsing_inv_mul _ (by rw [dif_105]; exact isUnit_one)
  have h_loc_4178 : (finite_type_of_open_fiber_point (arithmeticAction_1 γ.1 τ))⁻¹ = real_matrix_of_int γ.1 * (finite_type_of_open_fiber_point τ)⁻¹ * (real_matrix_of_int γ.1)ᵀ := by
    rw [h_arg_12621]
    refine Matrix.inv_eq_left_inv ?_
    have hT : (real_matrix_of_int γ.1)ᵀ * (real_matrix_of_int (γ⁻¹).1)ᵀ = 1 := by rw [← transpose_mul, hHG, transpose_one]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (real_matrix_of_int γ.1)ᵀ, hT, Matrix.one_mul, ← Matrix.mul_assoc (finite_type_of_open_fiber_point τ)⁻¹, h_loc_14689,
      Matrix.one_mul, hGH]
  have valuation_extension_6 : ∀ i : (↑(F₀ : Set (upper_half_plane_relation g ℤ))),
      (∀ B ∈ 𝔩, adj i.1 * toR B = toR B * adj i.1) ∧ (finite_type_of_open_fiber_point τ)⁻¹ * (real_matrix_of_int i.1)ᵀ * finite_type_of_open_fiber_point τ = adj i.1 :=
    fun i => by
      obtain ⟨h1, h2⟩ := multivariate_relation_estimate g 𝔩 τ₀ (real_matrix_of_int i.1) hN (h_mem_2242 i.1 i.2)
      exact ⟨h1, h2 τ h_loc_22393⟩
  let 𝒜 : Set (upper_half_plane_relation g ℤ) := Set.range fun i : (↑(F₀ : Set (upper_half_plane_relation g ℤ))) => γ.1 * i.1 * (γ⁻¹).1
  have h_loc_12601 : ∀ z : upper_half_plane_relation g ℤ, real_matrix_of_int (γ.1 * z * (γ⁻¹).1) = real_matrix_of_int γ.1 * real_matrix_of_int z * real_matrix_of_int (γ⁻¹).1 :=
    fun z => by rw [real_matrix_of_int_mul_3, real_matrix_of_int_mul_3]
  have trace_bound_of_entry_bounds : ∀ A ∈ 𝒜, ((real_matrix_of_int A)ᵀ * finite_type_of_open_fiber_point (arithmeticAction_1 γ.1 τ) * real_matrix_of_int A * (finite_type_of_open_fiber_point (arithmeticAction_1 γ.1 τ))⁻¹).trace ≤ ν := by
    rintro _ ⟨i, rfl⟩
    rw [h_loc_4178, h_arg_12621, h_loc_12601, invariant_matrix_of_lie_action _ _ _ _ hHG, (valuation_extension_6 i).2]
    exact h_le_4598 i.1 i.2
  have hadj : ∀ A ∈ 𝒜, (finite_type_of_open_fiber_point (arithmeticAction_1 γ.1 τ))⁻¹ * (real_matrix_of_int A)ᵀ * finite_type_of_open_fiber_point (arithmeticAction_1 γ.1 τ) ∈
      Submodule.span ℝ (real_matrix_of_int '' 𝒜) := by
    rintro _ ⟨i, rfl⟩
    rw [h_loc_4178, h_arg_12621, h_loc_12601, conjugate_transpose_identity _ _ _ _ hHG, (valuation_extension_6 i).2]
    obtain ⟨b, hb⟩ := h_loc_24000 (adj i.1) (valuation_extension_6 i).1
    rw [← hb, Finset.mul_sum, Finset.sum_mul]
    refine Submodule.sum_mem _ fun j _ => ?_
    rw [Matrix.mul_smul, Matrix.smul_mul, ← h_loc_12601]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨_, ⟨j, rfl⟩, rfl⟩)
  refine ⟨(h_arg_6425, CompatibleLieCongruences fun i => γ.1 * i.1 * (γ⁻¹).1), ⟨⟨h_arg_8337 γ rfl N h_loc_2886, arithmeticAction_1 γ.1 τ, hσ, ?_⟩,
    _, ?_, rfl⟩, ?_⟩
  · rw [hact]; exact (h_arg_12092 τ hτ).1 h_loc_21257
  · intro i _ p q
    have noe_100 := hC (finite_type_of_open_fiber_point (arithmeticAction_1 γ.1 τ)) _ ν 𝒜 (integral_polynomial_data_1 _ hσ).1 hν trace_bound_of_entry_bounds _ ⟨i, rfl⟩ (hadj _ ⟨i, rfl⟩) p q
    have h := abs_le.1 (noe_100.trans (Int.le_ceil _))
    exact ⟨by exact_mod_cast h.1, by exact_mod_cast h.2⟩
  · have hW : CompatibleLieCongruences (fun i => γ.1 * i.1 * (γ⁻¹).1) = real_matrix_of_int γ.1 * (complex_of_rooted_direction_system τ₀ - A₀) * real_matrix_of_int (γ⁻¹).1 := by
      simp only [CompatibleLieCongruences, ← ha, Finset.mul_sum, Finset.sum_mul, Matrix.mul_smul, Matrix.smul_mul, h_loc_12601]
    have h_loc_2541 : arithmeticAction_1 γ.1 '' analytic_sequence_of_auxiliary_hypotheses 𝔩 τ₀ = analytic_sequence_of_auxiliary_hypotheses h_arg_6425 (upper_half_plane_action (exists_derivation_over_algebraic_extension γ.1) τ₀) := by
      rw [← (h_arg_12092 τ₀ h_loc_6163).2.2.2.1]
      exact Set.image_congr fun x _ => hact _ _
    obtain ⟨h_arg_7659, -⟩ := gram_matrix_transform_inverse γ τ₀ h_loc_6163
    have h_loc_3350 : complex_of_rooted_direction_system (upper_half_plane_action (exists_derivation_over_algebraic_extension γ.1) τ₀) = real_matrix_of_int γ.1 * complex_of_rooted_direction_system τ₀ * real_matrix_of_int (γ⁻¹).1 := by
      rw [← hact]; exact h_arg_7659
    have hA' := hconj A₀ hA₀
    rw [h_loc_2541]
    ext σ'
    simp only [valuation_scalar, analytic_sequence_of_auxiliary_hypotheses, Set.mem_ofPred_eq, hW, h_loc_3350]
    have hsplit : complex_of_rooted_direction_system σ' - real_matrix_of_int γ.1 * (complex_of_rooted_direction_system τ₀ - A₀) * real_matrix_of_int (γ⁻¹).1 =
        (complex_of_rooted_direction_system σ' - real_matrix_of_int γ.1 * complex_of_rooted_direction_system τ₀ * real_matrix_of_int (γ⁻¹).1) + real_matrix_of_int γ.1 * A₀ * real_matrix_of_int (γ⁻¹).1 := by
      simp only [Matrix.mul_sub, Matrix.sub_mul]; abel
    rw [hsplit]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨h1, by simpa using (derivation_residue_set h_arg_6425).sub_mem h2 hA'⟩
    · rintro ⟨h1, h2⟩
      exact ⟨h1, (derivation_residue_set h_arg_6425).add_mem h2 hA'⟩

end SiegelGeometry
