import Mathlib
import P.WittCoordinateLift_M28223
import P.ValuationPowDegreeLeOfTotalDegreeLe_M62824

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace residue_matrix_condition_6.WeierstrassPolynomials_1

open scoped Polynomial

noncomputable section

def weierstrass_point_condition_2 {K : Type} [Field K] [CharZero K] (W : WeierstrassCurve K) (l : AlgebraicClosure K) :
    Prop :=
  ∃ IterateGrowthBounds : WeierstrassCurve.VariableChange (AlgebraicClosure K),
    IterateGrowthBounds • W.baseChange (AlgebraicClosure K) = MarkedLabel l

def ceil_scaled_log_height_bound (d : ℕ) (hl : ℝ) (N : ℕ) : ℕ :=
  ⌈36000 * (d : ℝ) * (3 * hl + 26 * Real.log (6 * (N : ℝ)))⌉₊

def curve_level_le_weierstrass_height_bound_pow : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (W : WeierstrassCurve K) [W.IsElliptic] (N : ℕ)
    (l : AlgebraicClosure K), weierstrass_point_condition_2 W l → ¬ weierstrass_curve_condition_2 W → curve_level_condition W N →
      N ≤ ceil_scaled_log_height_bound (Module.finrank ℚ K) (affineHeight_1 l) N ^ 90

def Med_100 (L : PeriodPair) : Prop :=
  0 < (L.ω₂ / L.ω₁).im ∧ |(L.ω₂ / L.ω₁).re| ≤ 1 / 2 ∧ 1 ≤ ‖L.ω₂ / L.ω₁‖

def eventually_cubic_difference_relation (L : PeriodPair) (c : ℂ) : ℂ[X] :=
  (Polynomial.X + Polynomial.C (c / 3)) ^ 3 -
    Polynomial.C (L.g₂ / 4) * (Polynomial.X + Polynomial.C (c / 3)) - Polynomial.C (L.g₃ / 4)

structure PeriodPairCorrespondence (l : ℂ) where
  L1 : PeriodPair
  L2 : PeriodPair
  M : Matrix (Fin 2) (Fin 2) ℤ
  finite_scale_reduction : Med_100 L1
  exists_germ_transform : Med_100 L2
  first_period_eq : L1.ω₁ = (M 0 0 : ℂ) * L2.ω₁ + (M 0 1 : ℂ) * L2.ω₂
  hM1 : L1.ω₂ = (M 1 0 : ℂ) * L2.ω₁ + (M 1 1 : ℂ) * L2.ω₂
  prim : ∀ k : ℕ, (∀ i j, (k : ℤ) ∣ M i j) → k = 1
  weighted_density : eventually_cubic_difference_relation L1 (exists_adjoin_generator_smul_sq l) = f l

namespace PeriodPairCorrespondence

variable {l : ℂ} (Λ : PeriodPairCorrespondence l)

def N : ℕ := Λ.M.det.natAbs

def eval_sum_elim_eq_algebra_map_mul (i : Fin 4) : PeriodPair := if (i : ℕ) < 2 then Λ.L1 else Λ.L2

def trace_mul_nilpotent_eq_zero (i : Fin 4) : ℂ[X] := eventually_cubic_difference_relation (Λ.eval_sum_elim_eq_algebra_map_mul i) (exists_adjoin_generator_smul_sq l)

def period_coordinate_eq_ratio (i : Fin 4) (z : ℂ) : ℂ := PeriodPair.weierstrassP (Λ.eval_sum_elim_eq_algebra_map_mul i) z - exists_adjoin_generator_smul_sq l / 3

def weierstrass_function_component (i : Fin 4) (z : ℂ) : ℂ := PeriodPair.derivWeierstrassP (Λ.eval_sum_elim_eq_algebra_map_mul i) z / 2

def exists_bounded_degree_map (z : Fin 4 → ℂ) : Fin 8 → ℂ :=
  Fin.addCases (m := 4) (n := 4) (fun i => Λ.period_coordinate_eq_ratio i (z i)) (fun i => Λ.weierstrass_function_component i (z i))

def weierstrass_constants : Fin 4 → ℂ := ![Λ.L1.ω₁, Λ.L1.ω₂, Λ.L2.ω₁, Λ.L2.ω₂]

def ad_sq_sub_two_i_smul_ad_eq_zero : Fin 8 → ℂ := Λ.exists_bounded_degree_map fun i => Λ.weierstrass_constants i / 2

def CompatibleLieEmbedding : AddSubgroup (Fin 4 → ℂ) :=
  AddSubgroup.pi Set.univ fun i => (Λ.eval_sum_elim_eq_algebra_map_mul i).lattice.toAddSubgroup

def coordinate_product_multilinear : Matrix (Fin 4) (Fin 2) ℂ :=
  Matrix.of ![![(Λ.M 0 0 : ℂ), (Λ.M 0 1 : ℂ)], ![(Λ.M 1 0 : ℂ), (Λ.M 1 1 : ℂ)], ![1, 0], ![0, 1]]

def adic_unit_subgroup : Submodule ℂ (Fin 4 → ℂ) := LinearMap.range (Matrix.toLin' Λ.coordinate_product_multilinear)

def tez_100 : Fin 4 → ℂ := fun k => Λ.coordinate_product_multilinear k 0

def twm_100 : Fin 4 → ℂ := fun k => Λ.coordinate_product_multilinear k 1

end PeriodPairCorrespondence

abbrev GeneratedDegreeBound : Type := MvPolynomial (Fin 8) ℂ

def definable_exists_coordinates (i : Fin 4) : GeneratedDegreeBound := MvPolynomial.X (Fin.castAdd 4 i)

def integer_constraint_entry (i : Fin 4) : GeneratedDegreeBound := MvPolynomial.X (Fin.natAdd 4 i)

def weierstrass_coordinate_hom : MvPolynomial (Fin 4) ℂ →ₐ[ℂ] GeneratedDegreeBound := MvPolynomial.rename (Fin.castAdd 4)

namespace PeriodPairCorrespondence

variable {l : ℂ} (Λ : PeriodPairCorrespondence l)

def generated_algebra_coordinate_derivation (i : Fin 4) : Derivation ℂ GeneratedDegreeBound GeneratedDegreeBound :=
  (2 * integer_constraint_entry i) • MvPolynomial.pderiv (Fin.castAdd 4 i) +
    (Polynomial.aeval (definable_exists_coordinates i) (Polynomial.derivative (Λ.trace_mul_nilpotent_eq_zero i))) • MvPolynomial.pderiv (Fin.natAdd 4 i)

def exists_monic_division_degree_bound (v : Fin 4 → ℂ) : Derivation ℂ GeneratedDegreeBound GeneratedDegreeBound := ∑ i, v i • Λ.generated_algebra_coordinate_derivation i

def transform_generated_degree (κ : Fin 2 → ℕ) : GeneratedDegreeBound → GeneratedDegreeBound :=
  (⇑(Λ.exists_monic_division_degree_bound Λ.tez_100))^[κ 0] ∘ (⇑(Λ.exists_monic_division_degree_bound Λ.twm_100))^[κ 1]

end PeriodPairCorrespondence

def BoundedTranscendenceData (ℓ : ℕ) : ℕ := ℓ ^ 14

def LocalModelCompatibility (ℓ : ℕ) : ℕ := 2 * 10 ^ 5 * BoundedTranscendenceData ℓ ^ 2

def weierstrass_root_parameters {K1 : Type} [Field K1] (l1 : K1) (r : Fin 3 → K1) : Fin 9 → K1 :=
  ![1, l1, -(1 + l1), -(r 0 + r 1 + r 2), r 0 * r 1 + r 0 * r 2 + r 1 * r 2, -(r 0 * r 1 * r 2),
    r 0, r 1, r 2]

def lie_residual_commutes {K1 : Type} [Field K1] [CharZero K1] (l1 : K1) (N : ℕ) : ℝ :=
  3 * affineHeight_1 l1 + 26 * Real.log (6 * (N : ℝ))

def weierstrass_field_condition : Prop :=
  ∀ (l : ℂ) (Λ : PeriodPairCorrespondence l) (ℓ : ℕ) (K1 : Type) [Field K1] [NumberField K1] (ι : K1 →+* ℂ) (l1 : K1)
    (r : Fin 3 → K1), ι l1 = l →
    Λ.trace_mul_nilpotent_eq_zero 2 = ∏ i : Fin 3, (Polynomial.X - Polynomial.C (ι (r i))) →
    Height.logHeight (weierstrass_root_parameters l1 r) / (Module.finrank ℚ K1 : ℝ) ≤ lie_residual_commutes l1 Λ.N →
    1000 * (Module.finrank ℚ K1 : ℝ) * lie_residual_commutes l1 Λ.N ≤ ℓ → 46000 ≤ ℓ →
      ∃ F : MvPolynomial (Fin 4) ℤ, F ≠ 0 ∧ (∀ i, F.degreeOf i < BoundedTranscendenceData ℓ) ∧
        ∀ κ : Fin 2 → ℕ, κ 0 + κ 1 < LocalModelCompatibility ℓ →
          MvPolynomial.aeval Λ.ad_sq_sub_two_i_smul_ad_eq_zero (Λ.transform_generated_degree κ (weierstrass_coordinate_hom (MvPolynomial.map (Int.castRingHom ℂ) F))) = 0

def analytic_zero_locus_closedness : Prop :=
  ∀ (l : ℂ) (Λ : PeriodPairCorrespondence l) (D T : ℕ), 9 * ((144 * D) ^ 2 + 1) < T →
    ∀ F : MvPolynomial (Fin 4) ℂ, F ≠ 0 → (∀ i, F.degreeOf i < D) →
      (∀ κ : Fin 2 → ℕ, κ 0 + κ 1 < T → MvPolynomial.aeval Λ.ad_sq_sub_two_i_smul_ad_eq_zero (Λ.transform_generated_degree κ (weierstrass_coordinate_hom F)) = 0) →
      (∀ β : ℂ, (∀ z ∈ Λ.L1.lattice, β * z ∈ Λ.L1.lattice) → ∃ n : ℤ, β = n) →
        Λ.N ≤ (144 * D) ^ 6

def uniform_complex_degree_bound : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (W : WeierstrassCurve K) [W.IsElliptic]
    (l : AlgebraicClosure K), weierstrass_point_condition_2 W l → affineHeight_1 l ≤ affineHeight_1 W.j + 10

def log_six_mul_le_rpow_bound : Prop :=
  ∀ N : ℕ, 1 ≤ N → Real.log (6 * (N : ℝ)) ≤ 180 * (6 * (N : ℝ)) ^ ((1 : ℝ) / 180)

def SiegelGeneratorStep : Prop := curve_level_le_weierstrass_height_bound_pow → uniform_complex_degree_bound → log_six_mul_le_rpow_bound → real_scale_condition (10 ^ 1800) 180

theorem quadratic_lt_local_model_bound (ℓ : ℕ) (hℓ : 1 ≤ ℓ) : 9 * ((144 * BoundedTranscendenceData ℓ) ^ 2 + 1) < LocalModelCompatibility ℓ := by
  have hD : 1 ≤ BoundedTranscendenceData ℓ ^ 2 := Nat.one_le_pow _ _ (Nat.one_le_pow _ _ hℓ)
  unfold LocalModelCompatibility
  rw [mul_pow]
  omega

theorem nonneg_of_filtration_level (ℓ : ℕ) (hℓ : 144 ≤ ℓ) : (144 * BoundedTranscendenceData ℓ) ^ 6 ≤ ℓ ^ 90 := by
  unfold BoundedTranscendenceData
  calc (144 * ℓ ^ 14) ^ 6 = 144 ^ 6 * ℓ ^ 84 := by ring
    _ ≤ ℓ ^ 6 * ℓ ^ 84 := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hℓ 6)
    _ = ℓ ^ 90 := by ring

theorem weierstrass_constants_mem_unit_subgroup {l : ℂ} (Λ : PeriodPairCorrespondence l) : Λ.weierstrass_constants ∈ Λ.adic_unit_subgroup := by
  refine ⟨![Λ.L2.ω₁, Λ.L2.ω₂], ?_⟩
  ext k
  fin_cases k <;>
    simp [PeriodPairCorrespondence.weierstrass_constants, PeriodPairCorrespondence.coordinate_product_multilinear, Matrix.toLin'_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
      Λ.first_period_eq, Λ.hM1]

theorem weierstrass_constants_mem_compatible_embedding {l : ℂ} (Λ : PeriodPairCorrespondence l) : Λ.weierstrass_constants ∈ Λ.CompatibleLieEmbedding := by
  intro k _
  fin_cases k <;> simp [PeriodPairCorrespondence.weierstrass_constants, PeriodPairCorrespondence.eval_sum_elim_eq_algebra_map_mul, PeriodPair.ω₁_mem_lattice, PeriodPair.ω₂_mem_lattice]

end

end residue_matrix_condition_6.WeierstrassPolynomials_1
