import Mathlib
import P.ModularHeightProperty_M91102
import P.WeierstrassArithmeticLaw_M59705
import P.BoundedEliminantAdd_M94408
import P.WeierstrassDedekindValuationCondition_M52144
import P.ExistsPeriodPairAdjoin_M96322
import P.WeierstrassMapAdditive_M72305
import P.ExistsQuarticDuplicationMatrix_M72940
import P.MulMemLatticeIffSmulEqZero_M52327
import P.MarkedLabelAlgebraMap_M69380
import P.MarkedLabelAlgebraMap_M61209
import P.AnalyticImpliesFiniteCondition_M55562
import P.LogHeightIntLeOfAbsLe_M37046
import P.EllipticExtensionProperty_M44193

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace AnalyticFieldExtensions_1.EllipticFieldExtensions.WeierstrassDuplication

open Polynomial WeierstrassCurve.Affine IntermediateField

noncomputable section

theorem coordinate_log_height_le {F : Type} [Field F] [NumberField F] [DecidableEq F] (l : F)
    (C : AddSubgroup (residue_matrix_condition_6.MarkedLabel l).toAffine.Point) (i : Fin 6) :
    Height.logHeight₁ (residue_matrix_condition_6.V.characteristic_points l C i) ≤ Height.logHeight (residue_matrix_condition_6.V.characteristic_points l C) := by
  rw [Height.logHeight₁_eq_logHeight]
  have e : ![residue_matrix_condition_6.V.characteristic_points l C i, 1] = residue_matrix_condition_6.V.characteristic_points l C ∘ ![i, 0] := by
    funext k
    fin_cases k <;> rfl
  rw [e]
  exact Height.logHeight_comp_le _ _

theorem log_height_cubic_discriminant_le {F : Type} [Field F] [NumberField F] (q r : F) :
    Height.logHeight₁ (q ^ 3 / (q ^ 3 - r ^ 2)) ≤
      (Module.finrank ℚ F : ℝ) * Real.log 2 + 6 * Height.logHeight₁ q +
        2 * Height.logHeight₁ r := by
  rw [div_eq_mul_inv]
  have h1 := Height.logHeight₁_mul_le (q ^ 3) (q ^ 3 - r ^ 2)⁻¹
  rw [Height.logHeight₁_inv, Height.logHeight₁_pow] at h1
  have h2 := Height.logHeight₁_sub_le (q ^ 3) (r ^ 2)
  rw [Height.logHeight₁_pow, Height.logHeight₁_pow] at h2
  have hw : (Height.totalWeight F : ℝ) = (Module.finrank ℚ F : ℝ) := by
    exact_mod_cast NumberField.totalWeight_eq_finrank F
  rw [hw] at h2
  push_cast at h1 h2
  linarith

theorem exists_marked_polynomial_with_coeff {characteristic_locus : Type} [Field characteristic_locus] [CharZero characteristic_locus] [DecidableEq characteristic_locus] (l : characteristic_locus)
    (C : AddSubgroup (residue_matrix_condition_6.MarkedLabel l).toAffine.Point) :
    (residue_matrix_condition_6.g l C).coeff 1 = l - 5 * residue_matrix_condition_6.affine_height_le_of_pullback_vanishes l C ∧
      (residue_matrix_condition_6.g l C).coeff 0 = -4 * residue_matrix_condition_6.exists_adjoin_generator_smul_sq l * residue_matrix_condition_6.affine_height_le_of_pullback_vanishes l C - 7 * residue_matrix_condition_6.homogeneous_quotient_span_eq_iff l C := by
  constructor <;> simp [residue_matrix_condition_6.g, coeff_X, coeff_C, coeff_X_pow]

theorem map_marked_label {R S : Type} [Field R] [Field S] (φ : R →+* S) (l : R) :
    (residue_matrix_condition_6.MarkedLabel l).map φ = residue_matrix_condition_6.MarkedLabel (φ l) := by
  ext <;> simp [residue_matrix_condition_6.MarkedLabel, residue_matrix_condition_6.exists_adjoin_generator_smul_sq]

theorem exists_quartic_duplication_matrix (F : IntermediateField ℚ ℂ) [FiniteDimensional ℚ F] (analytic_at_of_local_condition : F)
    (hlo_200 : algebraMap F ℂ analytic_at_of_local_condition ≠ 0) (level_ne_one : algebraMap F ℂ analytic_at_of_local_condition ≠ 1) (L : PeriodPair)
    (hc : residue_matrix_condition_6.WeierstrassPolynomials_1.eventually_cubic_difference_relation L (residue_matrix_condition_6.exists_adjoin_generator_smul_sq (algebraMap F ℂ analytic_at_of_local_condition)) = residue_matrix_condition_6.f (algebraMap F ℂ analytic_at_of_local_condition))
    (w : ℂ) (N : ℕ) (hN : 0 < N) (h_le_1960 : (N : ℂ) * w ∈ L.lattice)
    (stable_subspace_of_commuting_span : ∀ k : ℕ, 0 < k → (k : ℂ) * w ∈ L.lattice → N ≤ k)
    (L' : PeriodPair) (hL' : EllipticFunctionArithmetic.G.period_pair_compatibility_1 L L' w)
    (adjoint_relation_of_local_coordinates : (residue_matrix_condition_6.MarkedLabel analytic_at_of_local_condition).toAffine.Point)
    (adj_101 : ∀ m : (residue_matrix_condition_6.MarkedLabel analytic_at_of_local_condition).toAffine.Point →+ (residue_matrix_condition_6.MarkedLabel (algebraMap F ℂ analytic_at_of_local_condition)).toAffine.Point,
      (∀ (x y : F) (h : (residue_matrix_condition_6.MarkedLabel analytic_at_of_local_condition).toAffine.Nonsingular x y),
        ∃ h' : (residue_matrix_condition_6.MarkedLabel (algebraMap F ℂ analytic_at_of_local_condition)).toAffine.Nonsingular (algebraMap F ℂ x)
          (algebraMap F ℂ y), m (.some x y h) = .some _ _ h') →
      m adjoint_relation_of_local_coordinates = EllipticFunctionArithmetic.G.period_point L (algebraMap F ℂ analytic_at_of_local_condition) w) :
    residue_matrix_condition_6.affineHeight_1 (EllipticFunctionArithmetic.P.minimal_polynomial_matrix_identity L') ≤ residue_matrix_condition_6.affineHeight_1 (1728 : ℂ) + Real.log 2 +
      8 * (5 * residue_matrix_condition_6.affineHeight_1 (algebraMap F ℂ analytic_at_of_local_condition) + 25 * Real.log (6 * (N : ℝ))) := by
  classical
  have : NumberField F := {}
  set ι := algebraMap F ℂ with h_arg_7691
  obtain ⟨m, h_inj_166, h_arg_9908⟩ := residue_matrix_condition_6.C.weierstrass_arithmetic_law F ℂ ι analytic_at_of_local_condition
  have h_le_4108 := adj_101 m h_arg_9908
  have hao : addOrderOf (EllipticFunctionArithmetic.G.period_point L (ι analytic_at_of_local_condition) w) = N := by
    refine (addOrderOf_eq_iff hN).2
      ⟨(EllipticFunctionArithmetic.G.WeierstrassExtensions.mul_mem_lattice_iff_smul_eq_zero (ι analytic_at_of_local_condition) L hc w N).1 h_le_1960, fun k hk matrix_comparison_of_local_data h => ?_⟩
    exact absurd (stable_subspace_of_commuting_span k matrix_comparison_of_local_data ((EllipticFunctionArithmetic.G.WeierstrassExtensions.mul_mem_lattice_iff_smul_eq_zero (ι analytic_at_of_local_condition) L hc w k).2 h)) (not_le.2 hk)
  have h_loc_11397 : addOrderOf adjoint_relation_of_local_coordinates = N := by
    rw [← addOrderOf_injective m h_inj_166, h_le_4108, hao]
  have h_loc_12523 : IsOfFinAddOrder adjoint_relation_of_local_coordinates := addOrderOf_pos_iff.1 (h_loc_11397 ▸ hN)
  have : Finite (AddSubgroup.zmultiples adjoint_relation_of_local_coordinates) := h_loc_12523.finite_zmultiples
  have h_loc_11950 : residue_matrix_condition_6.valuation_pow_degree_le_of_total_degree_le analytic_at_of_local_condition (AddSubgroup.zmultiples adjoint_relation_of_local_coordinates) = N := by
    unfold residue_matrix_condition_6.valuation_pow_degree_le_of_total_degree_le
    rw [Nat.card_zmultiples, h_loc_11397]
  have wed_100 := (residue_matrix_condition_6.F.weierstrass_field_condition_holds_2 F ℂ ι analytic_at_of_local_condition m h_arg_9908 (AddSubgroup.zmultiples adjoint_relation_of_local_coordinates)).2.2.2.2
  rw [AddMonoidHom.map_zmultiples, h_le_4108] at wed_100
  have h_mem_1872 : L.lattice ≤ L'.lattice := fun z hz => (hL' z).2 ⟨0, by simpa using hz⟩
  have h1 := residue_matrix_condition_6.WeierstrassPolynomials_1.weierstrass_zeta_property_1 (ι analytic_at_of_local_condition) L L' hc h_mem_1872
  rw [EllipticFunctionArithmetic.G.WeierstrassExtensions.marked_label_span_eq_zmultiples (ι analytic_at_of_local_condition) L L' hc w hL'] at h1
  have h_loc_2947 : residue_matrix_condition_6.WeierstrassPolynomials_1.eventually_cubic_difference_relation L' (residue_matrix_condition_6.exists_adjoin_generator_smul_sq (ι analytic_at_of_local_condition)) = (residue_matrix_condition_6.g analytic_at_of_local_condition (AddSubgroup.zmultiples adjoint_relation_of_local_coordinates)).map ι := by
    rw [h1]
    convert wed_100 using 2
  have c1 := congrArg (fun p : ℂ[X] => p.coeff 1) h_loc_2947
  have c0 := congrArg (fun p : ℂ[X] => p.coeff 0) h_loc_2947
  simp only [coeff_map, (EllipticFunctionArithmetic.G.WeierstrassExtensions.cubic_constant_coeff L' _).1, (EllipticFunctionArithmetic.G.WeierstrassExtensions.cubic_constant_coeff L' _).2] at c1 c0
  have ha : residue_matrix_condition_6.exists_adjoin_generator_smul_sq (ι analytic_at_of_local_condition) = ι (residue_matrix_condition_6.exists_adjoin_generator_smul_sq analytic_at_of_local_condition) := by simp [residue_matrix_condition_6.exists_adjoin_generator_smul_sq]
  rw [ha] at c1 c0
  set C0 := AddSubgroup.zmultiples adjoint_relation_of_local_coordinates with analytic_geometry
  obtain ⟨e1, e0⟩ := exists_marked_polynomial_with_coeff analytic_at_of_local_condition C0
  rw [e1] at c1
  rw [e0] at c0
  set A := residue_matrix_condition_6.exists_adjoin_generator_smul_sq analytic_at_of_local_condition
  set t1 := residue_matrix_condition_6.affine_height_le_of_pullback_vanishes analytic_at_of_local_condition C0
  set t2 := residue_matrix_condition_6.homogeneous_quotient_span_eq_iff analytic_at_of_local_condition C0
  set G2 : F := 4 * (A ^ 2 / 3 - (analytic_at_of_local_condition - 5 * t1)) with differential_eq
  set assemble_complex_blocks : F := 4 * (A ^ 3 / 27 - 4 * (A ^ 2 / 3 - (analytic_at_of_local_condition - 5 * t1)) * A / 12 -
    (-4 * A * t1 - 7 * t2)) with lift_compatibility_1
  simp only [map_mul, map_sub, map_neg, map_ofNat] at c1 c0
  have hg2 : L'.g₂ = ι G2 := by
    simp only [differential_eq, map_mul, map_sub, map_div₀, map_pow, map_ofNat]
    linear_combination (-4) * c1
  have hg3 : L'.g₃ = ι assemble_complex_blocks := by
    simp only [lift_compatibility_1, map_mul, map_sub, map_div₀, map_pow, map_ofNat, map_neg]
    linear_combination (-4) * c0 + (4 * ι A / 3) * c1
  have h_loc_12245 : (N : F) ≠ 0 := by exact_mod_cast hN.ne'
  set q := residue_matrix_condition_6.Q analytic_at_of_local_condition C0 with hq
  set r := residue_matrix_condition_6.R analytic_at_of_local_condition C0 with hr
  have hq' : G2 = 12 * (N : F) ^ 2 * q := by
    rw [hq, residue_matrix_condition_6.Q, h_loc_11950, differential_eq]
    field_simp
    ring
  have hr' : assemble_complex_blocks = -8 * (N : F) ^ 3 * r := by
    rw [hr, residue_matrix_condition_6.R, h_loc_11950, lift_compatibility_1]
    field_simp
    ring
  have h_loc_3099 : EllipticFunctionArithmetic.P.minimal_polynomial_matrix_identity L' = 1728 * ι (q ^ 3 / (q ^ 3 - r ^ 2)) := by
    have e : 1728 * G2 ^ 3 / (G2 ^ 3 - 27 * assemble_complex_blocks ^ 2) = 1728 * (q ^ 3 / (q ^ 3 - r ^ 2)) := by
      rw [hq', hr']
      have hk : (1728 * (N : F) ^ 6 : F) ≠ 0 := mul_ne_zero (by norm_num) (pow_ne_zero _ h_loc_12245)
      rw [show 1728 * (12 * (N : F) ^ 2 * q) ^ 3 = 1728 * ((1728 * (N : F) ^ 6) * q ^ 3) by ring,
        show (12 * (N : F) ^ 2 * q) ^ 3 - 27 * (-8 * (N : F) ^ 3 * r) ^ 2 =
          (1728 * (N : F) ^ 6) * (q ^ 3 - r ^ 2) by ring, mul_div_assoc,
        mul_div_mul_left _ _ hk]
    unfold EllipticFunctionArithmetic.P.minimal_polynomial_matrix_identity
    rw [hg2, hg3]
    have e' : ι (1728 * G2 ^ 3 / (G2 ^ 3 - 27 * assemble_complex_blocks ^ 2)) =
        1728 * ι G2 ^ 3 / (ι G2 ^ 3 - 27 * ι assemble_complex_blocks ^ 2) := by
      simp only [map_mul, map_sub, map_div₀, map_pow, map_ofNat]
    rw [← e', e, map_mul, map_ofNat]
  have h_ne_zero_573 : analytic_at_of_local_condition ≠ 0 := fun h => hlo_200 (by rw [h, map_zero])
  have h_ne_45 : analytic_at_of_local_condition ≠ 1 := fun h => level_ne_one (by rw [h, map_one])
  have hV := residue_matrix_condition_6.V.modular_height_property F analytic_at_of_local_condition h_ne_zero_573 h_ne_45 C0
  rw [h_loc_11950] at hV
  have hq4 := coordinate_log_height_le analytic_at_of_local_condition C0 4
  have h_loc_14692 := coordinate_log_height_le analytic_at_of_local_condition C0 5
  have h_le_3377 : Height.logHeight₁ q ≤ Height.logHeight (residue_matrix_condition_6.V.characteristic_points analytic_at_of_local_condition C0) := hq4
  have h_le_5524 : Height.logHeight₁ r ≤ Height.logHeight (residue_matrix_condition_6.V.characteristic_points analytic_at_of_local_condition C0) := h_loc_14692
  have hz := log_height_cubic_discriminant_le q r
  have hd := AnalyticFieldExtensions_1.EllipticFieldExtensions.ArchimedeanHeights.real_cast_finrank_rat_pos_1 F
  have h_loc_20866 : residue_matrix_condition_6.affineHeight_1 (ι (q ^ 3 / (q ^ 3 - r ^ 2))) ≤
      Real.log 2 + 8 * (5 * residue_matrix_condition_6.affineHeight_1 (ι analytic_at_of_local_condition) + 25 * Real.log (6 * (N : ℝ))) := by
    rw [AnalyticFieldExtensions_1.EllipticFieldExtensions.ArchimedeanHeights.affine_height_le_of_signed_selection F, residue_matrix_condition_6.G.affine_height_map F ℂ ι analytic_at_of_local_condition]
    rw [div_le_iff₀ hd] at hV ⊢
    nlinarith
  have halg : IsAlgebraic ℚ (ι (q ^ 3 / (q ^ 3 - r ^ 2))) := by
    have h := Algebra.IsAlgebraic.isAlgebraic (R := ℚ) (q ^ 3 / (q ^ 3 - r ^ 2))
    exact IntermediateField.isAlgebraic_iff.mp h
  have h1728 : IsAlgebraic ℚ (1728 : ℂ) := isAlgebraic_natCast 1728
  rw [h_loc_3099]
  have hm := AnalyticFieldExtensions_1.EllipticFieldExtensions.elliptic_extension_property _ _ h1728 halg
  linarith

theorem weierstrass_torsion_relation (l : ℂ) (hl : IsAlgebraic ℚ l) (hlo_200 : l ≠ 0) (level_ne_one : l ≠ 1) (L : PeriodPair)
    (hc : residue_matrix_condition_6.WeierstrassPolynomials_1.eventually_cubic_difference_relation L (residue_matrix_condition_6.exists_adjoin_generator_smul_sq l) = residue_matrix_condition_6.f l)
    (w : ℂ) (N : ℕ) (hN : 0 < N) (h_le_1960 : (N : ℂ) * w ∈ L.lattice)
    (stable_subspace_of_commuting_span : ∀ k : ℕ, 0 < k → (k : ℂ) * w ∈ L.lattice → N ≤ k)
    (L' : PeriodPair) (hL' : EllipticFunctionArithmetic.G.period_pair_compatibility_1 L L' w) :
    residue_matrix_condition_6.affineHeight_1 (EllipticFunctionArithmetic.P.minimal_polynomial_matrix_identity L') ≤ residue_matrix_condition_6.affineHeight_1 (1728 : ℂ) + Real.log 2 +
      8 * (5 * residue_matrix_condition_6.affineHeight_1 l + 25 * Real.log (6 * (N : ℝ))) := by
  classical
  have hfin := EllipticFunctionArithmetic.G.WeierstrassExtensions.period_point_torsion_of_multiple_mem_lattice l L hc w N hN h_le_1960
  obtain ⟨S, hS, h_loc_7240, h_loc_16711⟩ : ∃ S : Finset ℂ, (∀ z ∈ S, IsAlgebraic ℚ z) ∧ l ∈ S ∧
      ∀ (x y : ℂ) (h : (residue_matrix_condition_6.MarkedLabel l).toAffine.Nonsingular x y),
        EllipticFunctionArithmetic.G.period_point L l w = .some x y h → x ∈ S ∧ y ∈ S := by
    cases hT : EllipticFunctionArithmetic.G.period_point L l w with
    | zero =>
      refine ⟨{l}, by simpa using hl, by simp, fun x y h e => ?_⟩
      cases e
    | some x y h =>
      have h_loc_11950 : addOrderOf (Point.some x y h : (residue_matrix_condition_6.MarkedLabel l).toAffine.Point) ≠ 0 := by
        rw [← hT]
        exact (addOrderOf_pos_iff.2 hfin).ne'
      obtain ⟨hx, hy⟩ := residue_matrix_condition_6.WeierstrassPolynomials_1.weierstrass_algebraic_relation l hl x y h h_loc_11950
      refine ⟨{l, x, y}, ?_, by simp, fun x' y' h' e => ?_⟩
      · intro z hz
        simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl | rfl
        · exact hl
        · exact hx
        · exact hy
      · cases e
        simp
  obtain ⟨F, hF, hm⟩ := AnalyticFieldExtensions_1.EllipticFieldExtensions.ArchimedeanHeights.exists_finite_extension_containing S hS
  obtain ⟨analytic_at_of_local_condition, rfl⟩ : ∃ analytic_at_of_local_condition : F, algebraMap F ℂ analytic_at_of_local_condition = l := ⟨⟨l, hm l h_loc_7240⟩, rfl⟩
  have adj_101 : ∃ adjoint_relation_of_local_coordinates : (residue_matrix_condition_6.MarkedLabel analytic_at_of_local_condition).toAffine.Point,
      ∀ m : (residue_matrix_condition_6.MarkedLabel analytic_at_of_local_condition).toAffine.Point →+ (residue_matrix_condition_6.MarkedLabel (algebraMap F ℂ analytic_at_of_local_condition)).toAffine.Point,
        (∀ (x y : F) (h : (residue_matrix_condition_6.MarkedLabel analytic_at_of_local_condition).toAffine.Nonsingular x y),
          ∃ h' : (residue_matrix_condition_6.MarkedLabel (algebraMap F ℂ analytic_at_of_local_condition)).toAffine.Nonsingular (algebraMap F ℂ x)
            (algebraMap F ℂ y), m (.some x y h) = .some _ _ h') →
        m adjoint_relation_of_local_coordinates = EllipticFunctionArithmetic.G.period_point L (algebraMap F ℂ analytic_at_of_local_condition) w := by
    cases hT : EllipticFunctionArithmetic.G.period_point L (algebraMap F ℂ analytic_at_of_local_condition) w with
    | zero => exact ⟨0, fun m _ => map_zero m⟩
    | some x y h =>
      obtain ⟨hx, hy⟩ := h_loc_16711 x y h hT
      obtain ⟨x0, rfl⟩ : ∃ x0 : F, algebraMap F ℂ x0 = x := ⟨⟨x, hm x hx⟩, rfl⟩
      obtain ⟨frame_residual, rfl⟩ : ∃ frame_residual : F, algebraMap F ℂ frame_residual = y := ⟨⟨y, hm y hy⟩, rfl⟩
      have h0 : (residue_matrix_condition_6.MarkedLabel analytic_at_of_local_condition).toAffine.Nonsingular x0 frame_residual := by
        refine (WeierstrassCurve.Affine.map_nonsingular (residue_matrix_condition_6.MarkedLabel analytic_at_of_local_condition).toAffine
          (algebraMap F ℂ).injective x0 frame_residual).1 ?_
        convert h using 2
        exact map_marked_label (algebraMap F ℂ) analytic_at_of_local_condition
      refine ⟨.some x0 frame_residual h0, fun m hms => ?_⟩
      obtain ⟨h', e⟩ := hms x0 frame_residual h0
      rw [e]
  obtain ⟨adjoint_relation_of_local_coordinates, adj_101⟩ := adj_101
  exact exists_quartic_duplication_matrix F analytic_at_of_local_condition hlo_200 level_ne_one L hc w N hN h_le_1960 stable_subspace_of_commuting_span L' hL' adjoint_relation_of_local_coordinates adj_101

def weierstrass_auxiliary_polynomial : ℤ[X] := 256 * (X ^ 2 - X + 1) ^ 3

def weierstrass_relation_polynomial : ℤ[X] := X ^ 2 * (X - 1) ^ 2

theorem parameter_height_le_seven_mul_height_add : ∃ c : ℝ, ∀ x l : ℂ, IsAlgebraic ℚ x →
    256 * (l ^ 2 - l + 1) ^ 3 = x * (l ^ 2 * (l - 1) ^ 2) → residue_matrix_condition_6.affineHeight_1 l ≤ 7 * residue_matrix_condition_6.affineHeight_1 x + c := by
  refine ⟨(∑ i ∈ Finset.range 7, (Real.log 2 + residue_matrix_condition_6.affineHeight_1 ((weierstrass_auxiliary_polynomial.coeff i : ℤ) : ℂ) +
    residue_matrix_condition_6.affineHeight_1 (-((weierstrass_relation_polynomial.coeff i : ℤ) : ℂ)))) + Real.log 6, ?_⟩
  intro x l hx he
  set f : ℂ[X] := weierstrass_auxiliary_polynomial.map (Int.castRingHom ℂ) - C x * weierstrass_relation_polynomial.map (Int.castRingHom ℂ) with hf
  have hcoeff : ∀ i, f.coeff i = ((weierstrass_auxiliary_polynomial.coeff i : ℤ) : ℂ) + x * (-((weierstrass_relation_polynomial.coeff i : ℤ) : ℂ)) := by
    intro i
    simp only [hf, coeff_sub, coeff_C_mul, coeff_map, eq_intCast]
    ring
  have h_le_8091 : ∀ i, IsAlgebraic ℚ ((weierstrass_auxiliary_polynomial.coeff i : ℤ) : ℂ) := fun i => isAlgebraic_intCast _
  have hBi : ∀ i, IsAlgebraic ℚ (-((weierstrass_relation_polynomial.coeff i : ℤ) : ℂ)) := fun i => (isAlgebraic_intCast _).neg
  have h_loc_17004 : ∀ i, IsAlgebraic ℚ (f.coeff i) := by
    intro i
    rw [hcoeff]
    exact (h_le_8091 i).add (hx.mul (hBi i))
  have h_loc_5497 : f.eval 0 = 256 := by
    simp [hf, weierstrass_auxiliary_polynomial, weierstrass_relation_polynomial]
  have eq_zero_of_rat_mul_integral : f ≠ 0 := by
    intro h
    rw [h, eval_zero] at h_loc_5497
    norm_num at h_loc_5497
  have h_loc_2312 : f.eval l = 0 := by
    simp only [hf, weierstrass_auxiliary_polynomial, weierstrass_relation_polynomial, eval_sub, eval_mul, eval_C, eval_map, eval₂_mul, eval₂_pow,
      eval₂_add, eval₂_sub, eval₂_X, eval₂_one, eval₂_ofNat]
    linear_combination he
  have hA : weierstrass_auxiliary_polynomial.natDegree ≤ 6 := by
    unfold weierstrass_auxiliary_polynomial
    compute_degree
  have hB : weierstrass_relation_polynomial.natDegree ≤ 6 := by
    unfold weierstrass_relation_polynomial
    compute_degree
    norm_num
  have exists_weighted_homogeneous_monic_relation : f.natDegree ≤ 6 := by
    rw [hf]
    exact (natDegree_sub_le _ _).trans (max_le (natDegree_map_le.trans hA)
      ((natDegree_C_mul_le _ _).trans (natDegree_map_le.trans hB)))
  have scaled_root_bound := AnalyticFieldExtensions_1.EllipticFieldExtensions.ArchimedeanHeights.root_height_le_coeff_height_2 f eq_zero_of_rat_mul_integral h_loc_17004 l h_loc_2312
  have h_loc_5629 : ∀ i, residue_matrix_condition_6.affineHeight_1 (f.coeff i) ≤ residue_matrix_condition_6.affineHeight_1 x + (Real.log 2 +
      residue_matrix_condition_6.affineHeight_1 ((weierstrass_auxiliary_polynomial.coeff i : ℤ) : ℂ) + residue_matrix_condition_6.affineHeight_1 (-((weierstrass_relation_polynomial.coeff i : ℤ) : ℂ))) := by
    intro i
    rw [hcoeff]
    have h1 := AnalyticFieldExtensions_1.EllipticFieldExtensions.elliptic_extension_log_estimate _ _ (h_le_8091 i) (hx.mul (hBi i))
    have h2 := AnalyticFieldExtensions_1.EllipticFieldExtensions.elliptic_extension_property _ _ hx (hBi i)
    linarith
  have hsum : ∑ i ∈ Finset.range (f.natDegree + 1), residue_matrix_condition_6.affineHeight_1 (f.coeff i) ≤
      ∑ i ∈ Finset.range 7, residue_matrix_condition_6.affineHeight_1 (f.coeff i) :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_subset_range.mpr (by omega))
      (fun i _ _ => AnalyticFieldExtensions_1.EllipticFieldExtensions.ArchimedeanHeights.affine_height_nonneg_2 _ (h_loc_17004 i))
  have h_loc_4651 := Finset.sum_le_sum (s := Finset.range 7) (fun i _ => h_loc_5629 i)
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, nsmul_eq_mul] at h_loc_4651
  have exh_100 : Real.log (f.natDegree : ℝ) ≤ Real.log 6 := by
    rcases Nat.eq_zero_or_pos f.natDegree with h | h
    · rw [h, Nat.cast_zero, Real.log_zero]
      exact Real.log_nonneg (by norm_num)
    · exact Real.log_le_log (by exact_mod_cast h) (by exact_mod_cast exists_weighted_homogeneous_monic_relation)
  push_cast at h_loc_4651
  linarith

end

end AnalyticFieldExtensions_1.EllipticFieldExtensions.WeierstrassDuplication

namespace AnalyticFieldExtensions_1.EllipticFieldExtensions

theorem elliptic_locally_admissible : AnalyticFieldExtensions_1.EllipticFieldExtensions.is_locally_admissible := by
  obtain ⟨c1, hc1⟩ := AnalyticFieldExtensions_1.EllipticFieldExtensions.WeierstrassDuplication.parameter_height_le_seven_mul_height_add
  set c0 := residue_matrix_condition_6.affineHeight_1 (1728 : ℂ) + Real.log 2 + 40 * c1 + 200 * Real.log 6 with hc0
  refine ⟨280 + |c0|, by positivity, ?_⟩
  rintro N x y ⟨τ, τ', hτ', rfl, rfl⟩ hx
  have hN : 0 < N := by
    rcases Nat.eq_zero_or_pos N with h | h
    · exfalso
      have h1 := τ'.im_pos
      rw [← UpperHalfPlane.coe_im, hτ', h] at h1
      simp at h1
    · exact h
  have h_le_2560 : (N : ℂ) ≠ 0 := by exact_mod_cast hN.ne'
  obtain ⟨fixed_subfield, hF0, hm0⟩ := AnalyticFieldExtensions_1.EllipticFieldExtensions.ArchimedeanHeights.exists_finite_extension_containing {EllipticFunctionArithmetic.modular_function τ} (by simpa using hx)
  obtain ⟨l, hlo_200, level_ne_one, hlj, F', -, h_arg_7072, hF', -⟩ :=
    EllipticFunctionArithmetic.G.intermediate_field_integer_bound_2 fixed_subfield hF0 (EllipticFunctionArithmetic.modular_function τ) (hm0 _ (by simp))
  have h_loc_17284 : IsAlgebraic ℚ l := by
    have h := Algebra.IsAlgebraic.isAlgebraic (R := ℚ) (⟨l, h_arg_7072⟩ : F')
    exact IntermediateField.isAlgebraic_iff.mp h
  have he : 256 * (l ^ 2 - l + 1) ^ 3 = EllipticFunctionArithmetic.modular_function τ * (l ^ 2 * (l - 1) ^ 2) := by
    rw [EllipticFunctionArithmetic.G.WeierstrassExtensions.legendre_j_formula] at hlj
    have hd : l ^ 2 * (l - 1) ^ 2 ≠ 0 :=
      mul_ne_zero (pow_ne_zero _ hlo_200) (pow_ne_zero _ (sub_ne_zero.mpr level_ne_one))
    rw [← hlj, div_mul_cancel₀ _ hd]
  obtain ⟨L, -, hc⟩ := residue_matrix_condition_6.WeierstrassPolynomials_1.weierstrass_zeta_criterion l hlo_200 level_ne_one
  have hτ : 0 < ((τ : ℂ) / 1).im := by simpa using τ.im_pos
  have hj0 : EllipticFunctionArithmetic.P.minimal_polynomial_matrix_identity (residue_matrix_condition_6.WeierstrassPolynomials_1.ZetaPolynomial.period_pair_of_im_div_pos 1 τ hτ) = EllipticFunctionArithmetic.modular_function τ := by
    rw [EllipticFunctionArithmetic.G.WeierstrassExtensions.period_factor_eq_ratio_factor, div_one, EllipticFunctionArithmetic.complex_restrict_upper_half_plane]
  have h_loc_132 : EllipticFunctionArithmetic.P.minimal_polynomial_matrix_identity L = EllipticFunctionArithmetic.modular_function τ := (EllipticFunctionArithmetic.J.elliptic_analytic_property.2.1 L l hc).trans hlj
  obtain ⟨s, hs, h_le_610⟩ := EllipticFunctionArithmetic.J.elliptic_analytic_property.2.2 _ L (hj0.trans h_loc_132.symm)
  have pair_entry_mem_adjoin : ∀ z : ℂ, z ∈ L.lattice ↔ ∃ m n : ℤ, s * ((m : ℂ) + n * τ) = z := by
    intro z
    have e : z ∈ (L.lattice : Set ℂ) ↔
        z ∈ (fun u => s * u) '' ((residue_matrix_condition_6.WeierstrassPolynomials_1.ZetaPolynomial.period_pair_of_im_div_pos 1 τ hτ).lattice : Set ℂ) := by
      rw [h_le_610]
    rw [SetLike.mem_coe] at e
    rw [e]
    constructor
    · rintro ⟨u, hu, rfl⟩
      obtain ⟨m, n, rfl⟩ := PeriodPair.mem_lattice.mp hu
      exact ⟨m, n, by change s * ((m : ℂ) + n * τ) = s * ((m : ℂ) * 1 + n * τ); ring⟩
    · rintro ⟨m, n, rfl⟩
      exact ⟨_, PeriodPair.mem_lattice.mpr ⟨m, n, rfl⟩,
        by change s * ((m : ℂ) * 1 + n * τ) = s * ((m : ℂ) + n * τ); ring⟩
  have hsN : (N : ℂ) * (s / N) = s := mul_div_cancel₀ s h_le_2560
  have h_le_1960 : (N : ℂ) * (s / N) ∈ L.lattice := (pair_entry_mem_adjoin _).2 ⟨1, 0, by rw [hsN]; simp⟩
  have stable_subspace_of_commuting_span : ∀ k : ℕ, 0 < k → (k : ℂ) * (s / N) ∈ L.lattice → N ≤ k := by
    intro k hk h_le_3285
    obtain ⟨m, n, e⟩ := (pair_entry_mem_adjoin _).1 h_le_3285
    have e1 : s * ((N : ℂ) * ((m : ℂ) + n * τ) - k) = 0 := by
      linear_combination (N : ℂ) * e + (k : ℂ) * hsN
    have e2 : (N : ℂ) * ((m : ℂ) + n * τ) - k = 0 := (mul_eq_zero.mp e1).resolve_left hs
    have spe_100 : (((N : ℤ) * n : ℤ) : ℂ) * (τ : ℂ) + (((N : ℤ) * m - k : ℤ) : ℂ) = 0 := by
      push_cast
      linear_combination e2
    obtain ⟨-, h2⟩ := EllipticFunctionArithmetic.J.WeierstrassAnalysis.period_relation_trivial τ spe_100
    have hk' : (k : ℤ) = N * m := by linarith
    have h_loc_25007 : (0 : ℤ) < N := by exact_mod_cast hN
    have h_loc_22265 : (0 : ℤ) < k := by exact_mod_cast hk
    have hm : 1 ≤ m := by
      by_contra hm
      push Not at hm
      nlinarith
    have : (N : ℤ) ≤ k := by nlinarith
    exact_mod_cast this
  obtain ⟨L', hL'⟩ := residue_matrix_condition_6.WeierstrassPolynomials_1.WeierstrassPolynomial_3.exists_period_pair_adjoin_1 L (s / N) N hN h_le_1960
  have hq : s * (τ : ℂ) / (s / N) = (τ' : ℂ) := by
    rw [hτ']
    field_simp
  have hQ : 0 < (s * (τ : ℂ) / (s / N)).im := by
    rw [hq]
    exact τ'.im_pos
  have h_loc_23428 : (residue_matrix_condition_6.WeierstrassPolynomials_1.ZetaPolynomial.period_pair_of_im_div_pos (s / N) (s * τ) hQ).lattice = L'.lattice := by
    ext z
    rw [PeriodPair.mem_lattice, hL']
    constructor
    · rintro ⟨a, b, rfl⟩
      refine ⟨a, (pair_entry_mem_adjoin _).2 ⟨0, b, ?_⟩⟩
      change s * (((0 : ℤ) : ℂ) + b * τ) = (a : ℂ) * (s / N) + b * (s * τ) - a * (s / N)
      push_cast
      ring
    · rintro ⟨k, hk⟩
      obtain ⟨m, n, e⟩ := (pair_entry_mem_adjoin _).1 hk
      refine ⟨k + N * m, n, ?_⟩
      change ((k + N * m : ℤ) : ℂ) * (s / N) + n * (s * τ) = z
      push_cast
      linear_combination e + (m : ℂ) * hsN
  have h_loc_7449 : EllipticFunctionArithmetic.P.minimal_polynomial_matrix_identity L' = EllipticFunctionArithmetic.modular_function τ' := by
    rw [← EllipticFunctionArithmetic.G.WeierstrassExtensions.period_identity_of_lattice_eq _ _ h_loc_23428, EllipticFunctionArithmetic.G.WeierstrassExtensions.period_factor_eq_ratio_factor, hq, EllipticFunctionArithmetic.complex_restrict_upper_half_plane]
  have hb := AnalyticFieldExtensions_1.EllipticFieldExtensions.WeierstrassDuplication.weierstrass_torsion_relation l h_loc_17284 hlo_200 level_ne_one L hc (s / N) N hN h_le_1960 stable_subspace_of_commuting_span L' hL'
  rw [h_loc_7449] at hb
  have hlh := hc1 _ l hx he
  have h_loc_23052 := AnalyticFieldExtensions_1.EllipticFieldExtensions.ArchimedeanHeights.affine_height_nonneg_2 _ hx
  have h_le_5243 : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg (by exact_mod_cast hN)
  have h_loc_3459 : Real.log (6 * (N : ℝ)) = Real.log 6 + Real.log N :=
    Real.log_mul (by norm_num) (by exact_mod_cast hN.ne')
  rw [h_loc_3459] at hb
  have habs := le_abs_self c0
  have shifted_commutator_sandwich_eq_zero : 0 ≤ |c0| * residue_matrix_condition_6.affineHeight_1 (EllipticFunctionArithmetic.modular_function τ) := mul_nonneg (abs_nonneg _) h_loc_23052
  have mul_106 : 0 ≤ |c0| * Real.log (N : ℝ) := mul_nonneg (abs_nonneg _) h_le_5243
  have parabolic_lie_automorphism_exp_of_nilpotent_ad : (280 + |c0|) * (residue_matrix_condition_6.affineHeight_1 (EllipticFunctionArithmetic.modular_function τ) + Real.log (N : ℝ) + 1) =
      280 * residue_matrix_condition_6.affineHeight_1 (EllipticFunctionArithmetic.modular_function τ) + 280 * Real.log (N : ℝ) + 280 + |c0| * residue_matrix_condition_6.affineHeight_1 (EllipticFunctionArithmetic.modular_function τ) +
        |c0| * Real.log (N : ℝ) + |c0| := by ring
  rw [parabolic_lie_automorphism_exp_of_nilpotent_ad]
  linarith

end AnalyticFieldExtensions_1.EllipticFieldExtensions
