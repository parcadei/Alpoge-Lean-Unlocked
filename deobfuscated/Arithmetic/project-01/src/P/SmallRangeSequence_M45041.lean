import Mathlib
import P.ExistsMonicDivisionDegreeBound_M56924

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace residue_matrix_condition_6.WeierstrassPolynomials_1.Z

open residue_matrix_condition_6.WeierstrassPolynomials_1

noncomputable section

def small_range_polynomial_system_hypothesis : Prop :=
  ∀ (L : PeriodPair) (a b : ℂ), a ∉ L.lattice → b ∉ L.lattice →
    PeriodPair.weierstrassP L a = PeriodPair.weierstrassP L b →
    PeriodPair.derivWeierstrassP L a = PeriodPair.derivWeierstrassP L b → a - b ∈ L.lattice

def weierstrass_p_addition_formula : Prop :=
  ∀ (L : PeriodPair) (a b : ℂ), a ∉ L.lattice → b ∉ L.lattice → a + b ∉ L.lattice →
    PeriodPair.weierstrassP L a ≠ PeriodPair.weierstrassP L b →
      PeriodPair.weierstrassP L (a + b) =
        ((PeriodPair.derivWeierstrassP L a - PeriodPair.derivWeierstrassP L b) /
            (PeriodPair.weierstrassP L a - PeriodPair.weierstrassP L b)) ^ 2 / 4 -
          PeriodPair.weierstrassP L a - PeriodPair.weierstrassP L b

def period_growth_condition : Prop :=
  ∀ (L : PeriodPair) (x y : ℂ), y ^ 2 = 4 * x ^ 3 - L.g₂ * x - L.g₃ →
    ∃ z : ℂ, z ∉ L.lattice ∧ PeriodPair.weierstrassP L z = x ∧ PeriodPair.derivWeierstrassP L z = y

section h_arg_8017

variable {l : ℂ} (Λ : PeriodPairCorrespondence l)

def derivation_commutator_identity : Ideal GeneratedDegreeBound :=
  Ideal.span (Set.range fun i : Fin 4 => integer_constraint_entry i ^ 2 - Polynomial.aeval (definable_exists_coordinates i) (Λ.trace_mul_nilpotent_eq_zero i))

def polynomial_level_ideal (F : MvPolynomial (Fin 4) ℂ) (n : ℕ) : Ideal GeneratedDegreeBound :=
  derivation_commutator_identity Λ ⊔ Ideal.span {b | ∃ κ : Fin 2 → ℕ, κ 0 + κ 1 ≤ n ∧ b = Λ.transform_generated_degree κ (weierstrass_coordinate_hom F)}

def admissible_complex_quadruple (z : Fin 4 → ℂ) : Prop := ∀ i, z i ∉ (Λ.eval_sum_elim_eq_algebra_map_mul i).lattice

def integral_matrix_candidates (p : Ideal GeneratedDegreeBound) : Set (Fin 4 → ℂ) :=
  {z | admissible_complex_quadruple Λ z ∧ ∀ b ∈ p, MvPolynomial.aeval (Λ.exists_bounded_degree_map z) b = 0}

theorem eventually_transform_add_1 (v w : Fin 4 → ℂ) : Λ.exists_monic_division_degree_bound (v + w) = Λ.exists_monic_division_degree_bound v + Λ.exists_monic_division_degree_bound w := by
  simp [PeriodPairCorrespondence.exists_monic_division_degree_bound, add_smul, Finset.sum_add_distrib]

theorem division_bound_smul (c : ℂ) (v : Fin 4 → ℂ) : Λ.exists_monic_division_degree_bound (c • v) = c • Λ.exists_monic_division_degree_bound v := by
  simp [PeriodPairCorrespondence.exists_monic_division_degree_bound, Finset.smul_sum, smul_smul]

theorem relation_weight_eq_inv_prime : Λ.exists_monic_division_degree_bound 0 = 0 := by
  simp [PeriodPairCorrespondence.exists_monic_division_degree_bound]

def Stab (p : Ideal GeneratedDegreeBound) : Submodule ℂ (Fin 4 → ℂ) where
  carrier := {v | ∀ b ∈ p, Λ.exists_monic_division_degree_bound v b ∈ p}
  add_mem' := by
    intro v w wed_100 hw b hb
    show Λ.exists_monic_division_degree_bound (v + w) b ∈ p
    rw [eventually_transform_add_1, Derivation.add_apply]
    exact p.add_mem (wed_100 b hb) (hw b hb)
  zero_mem' := by
    intro b _
    rw [relation_weight_eq_inv_prime]
    simp
  smul_mem' := by
    intro c v wed_100 b hb
    show Λ.exists_monic_division_degree_bound (c • v) b ∈ p
    rw [division_bound_smul, Derivation.smul_apply]
    exact Submodule.smul_of_tower_mem p c (wed_100 b hb)

end h_arg_8017

def coordinate_subspace (J : Finset (Fin 4)) : Submodule ℂ (Fin 4 → ℂ) where
  carrier := {v | ∀ i, i ∉ J → v i = 0}
  add_mem' := by
    intro a b ha hb i hi
    simp [ha i hi, hb i hi]
  zero_mem' := by
    intro i _
    rfl
  smul_mem' := by
    intro c v wed_100 i hi
    simp [wed_100 i hi]

def proj {J : Finset (Fin 4)} {V : Submodule ℂ (Fin 4 → ℂ)} (h : IsCompl (coordinate_subspace J) V) :
    (Fin 4 → ℂ) →ₗ[ℂ] (Fin 4 → ℂ) :=
  (coordinate_subspace J).subtype ∘ₗ Submodule.projectionOnto (coordinate_subspace J) V h

section h_arg_5374

variable {l : ℂ} (Λ : PeriodPairCorrespondence l)

def sig {J : Finset (Fin 4)} {V : Submodule ℂ (Fin 4 → ℂ)} (h : IsCompl (coordinate_subspace J) V) : ℕ :=
  Module.finrank ℂ (Λ.adic_unit_subgroup.map (proj h))

def coordinate_period_subgroup (J : Finset (Fin 4)) : AddSubgroup (Fin 4 → ℂ) :=
  Λ.CompatibleLieEmbedding ⊓ (coordinate_subspace J).toAddSubgroup

end h_arg_5374

def iterated_partial_derivative_1 {B : Type} [CommRing B] [Algebra ℂ B] {n : ℕ} (δ : Fin n → Derivation ℂ B B)
    (μ : Fin n →₀ ℕ) : B → B :=
  (List.finRange n).foldr (fun j g => (⇑(δ j))^[μ j] ∘ g) id

def derivation_taylor_series_2 {B : Type} [CommRing B] [Algebra ℂ B] {n : ℕ} (δ : Fin n → Derivation ℂ B B)
    (α : B →+* ℂ) (b : B) : MvPowerSeries (Fin n) ℂ :=
  fun μ => (∏ j, ((μ j).factorial : ℂ))⁻¹ * α (iterated_partial_derivative_1 δ μ b)

def power_series_ideal_1 (n : ℕ) : Ideal (MvPowerSeries (Fin n) ℂ) :=
  RingHom.ker (MvPowerSeries.constantCoeff (σ := Fin n) (R := ℂ))

def wt (σ T' : ℕ) {n : ℕ} : Fin n → ℕ := fun j => if (j : ℕ) < σ then 1 else T'

section h_arg_2692

variable {l : ℂ} (Λ : PeriodPairCorrespondence l)

def series_of_degree_bound {n : ℕ} (u : Fin n → Fin 4 → ℂ) (w : Fin 4 → ℂ) : GeneratedDegreeBound → MvPowerSeries (Fin n) ℂ :=
  derivation_taylor_series_2 (fun j => Λ.exists_monic_division_degree_bound (u j)) (MvPolynomial.aeval (Λ.exists_bounded_degree_map w)).toRingHom

def GeneralPosition_1 (p : Ideal GeneratedDegreeBound) (J : Finset (Fin 4)) (Γ : Finset (Fin 4 → ℂ)) (p1 : Fin 4 → ℂ) : Prop :=
  p1 ∈ coordinate_subspace J ∧ ∀ i ∈ J, (∀ γ ∈ Γ, 2 * (p1 i + γ i) ∉ (Λ.eval_sum_elim_eq_algebra_map_mul i).lattice) ∧
    ∀ c : ℂ, definable_exists_coordinates i - MvPolynomial.C c ∈ p →
      2 * p1 i ∉ (Λ.eval_sum_elim_eq_algebra_map_mul i).lattice ∧ Λ.period_coordinate_eq_ratio i (p1 i) ≠ c ∧ Λ.period_coordinate_eq_ratio i (2 * p1 i) ≠ c

def SmallRangeSequence (p : Ideal GeneratedDegreeBound) (J : Finset (Fin 4)) (Γ : Finset (Fin 4 → ℂ)) (p1 z : Fin 4 → ℂ) :
    Prop :=
  z ∈ integral_matrix_candidates Λ p ∧ admissible_complex_quadruple Λ (z - p1) ∧
    ∀ γ ∈ Γ, admissible_complex_quadruple Λ (z + γ) ∧ ∀ i ∈ J, Λ.period_coordinate_eq_ratio i (p1 i + γ i) ≠ Λ.period_coordinate_eq_ratio i (z i - p1 i)

def translated_series_ideal (F : MvPolynomial (Fin 4) ℂ) (n : ℕ) (p : Ideal GeneratedDegreeBound) (J : Finset (Fin 4))
    (Γ : Finset (Fin 4 → ℂ)) (p1 : Fin 4 → ℂ) {m : ℕ} (u : Fin m → Fin 4 → ℂ)
    (γ : Fin 4 → ℂ) : Ideal (MvPowerSeries (Fin m) ℂ) :=
  Ideal.span {f | ∃ (z : Fin 4 → ℂ) (b : GeneratedDegreeBound), SmallRangeSequence Λ p J Γ p1 z ∧ b ∈ polynomial_level_ideal Λ F n ∧
    f = series_of_degree_bound Λ u (z + γ) b}

end h_arg_2692

abbrev polynomial_index_type_2 : Type := MvPolynomial (Fin 8 ⊕ Fin 8) ℂ

def coordinate_variable (i : Fin 4) : polynomial_index_type_2 := MvPolynomial.X (Sum.inl (Fin.castAdd 4 i))
def directional_valuation (i : Fin 4) : polynomial_index_type_2 := MvPolynomial.X (Sum.inl (Fin.natAdd 4 i))
def torsion_x_mem_valuation_subring (i : Fin 4) : polynomial_index_type_2 := MvPolynomial.X (Sum.inr (Fin.castAdd 4 i))
def coordinate_local_weight (i : Fin 4) : polynomial_index_type_2 := MvPolynomial.X (Sum.inr (Fin.natAdd 4 i))

def lift_paired_indices (J : Finset (Fin 4)) : Set (Fin 8) :=
  {k | ∃ i ∈ J, k = Fin.castAdd 4 i ∨ k = Fin.natAdd 4 i}

def four_point_parameter (l : ℂ) (i : Fin 4) : polynomial_index_type_2 :=
  (directional_valuation i - coordinate_local_weight i) ^ 2 - (MvPolynomial.C (exists_adjoin_generator_smul_sq l) + coordinate_variable i + torsion_x_mem_valuation_subring i) * (coordinate_variable i - torsion_x_mem_valuation_subring i) ^ 2

def spec (a : Fin 8 → ℂ) : polynomial_index_type_2 →ₐ[ℂ] GeneratedDegreeBound :=
  MvPolynomial.aeval (Sum.elim MvPolynomial.X fun k => MvPolynomial.C (a k))

section h_arg_1153

variable {l : ℂ} (Λ : PeriodPairCorrespondence l)

def four_coordinate_derivation (i : Fin 4) : Derivation ℂ polynomial_index_type_2 polynomial_index_type_2 :=
  (2 * coordinate_local_weight i) • MvPolynomial.pderiv (Sum.inr (Fin.castAdd 4 i)) +
    (Polynomial.aeval (torsion_x_mem_valuation_subring i) (Polynomial.derivative (Λ.trace_mul_nilpotent_eq_zero i))) •
      MvPolynomial.pderiv (Sum.inr (Fin.natAdd 4 i))

def directional_derivation (v : Fin 4 → ℂ) : Derivation ℂ polynomial_index_type_2 polynomial_index_type_2 := ∑ i, v i • four_coordinate_derivation Λ i

def shift_polynomial_index (κ : Fin 2 → ℕ) : polynomial_index_type_2 → polynomial_index_type_2 :=
  (⇑(directional_derivation Λ Λ.tez_100))^[κ 0] ∘ (⇑(directional_derivation Λ Λ.twm_100))^[κ 1]

def FiniteScaleParameters (l : ℂ) (J : Finset (Fin 4)) (D : ℕ) (F : MvPolynomial (Fin 4) ℂ) : polynomial_index_type_2 :=
  ∑ m ∈ F.support, MvPolynomial.C (F.coeff m) *
    ∏ i : Fin 4, if i ∈ J then (coordinate_variable i - torsion_x_mem_valuation_subring i) ^ (2 * D - 2 * m i) * four_point_parameter l i ^ m i
      else torsion_x_mem_valuation_subring i ^ m i

def generated_degree_set (F : MvPolynomial (Fin 4) ℂ) (D n : ℕ) (p : Ideal GeneratedDegreeBound) (J : Finset (Fin 4))
    (Γ : Finset (Fin 4 → ℂ)) (p1 : Fin 4 → ℂ) : Set GeneratedDegreeBound :=
  {b | ∃ (κ : Fin 2 → ℕ) (z : Fin 4 → ℂ), κ 0 + κ 1 ≤ n ∧ SmallRangeSequence Λ p J Γ p1 z ∧
    b = spec (Λ.exists_bounded_degree_map (z - p1)) (shift_polynomial_index Λ κ (FiniteScaleParameters l J D F))}

end h_arg_1153

def polynomial_differential_condition_3 : Prop :=
  ∀ (I : ℕ → Ideal GeneratedDegreeBound) (q : Ideal GeneratedDegreeBound), q.IsPrime → (∀ r < 9, I r ≤ I (r + 1)) → I 9 ≤ q →
    ∃ r < 9, ∃ p : Ideal GeneratedDegreeBound, p.IsPrime ∧ I (r + 1) ≤ p ∧ p ≤ q ∧
      ∃ e : GeneratedDegreeBound, e ∉ p ∧ ∃ c : ℕ, Ideal.span {e} * p ^ c ≤ I r

def polynomial_differentiation_property_1 : Prop :=
  ∀ (l : ℂ) (Λ : PeriodPairCorrespondence l) (z : Fin 4 → ℂ), admissible_complex_quadruple Λ z →
    ∀ b ∈ derivation_commutator_identity Λ, MvPolynomial.aeval (Λ.exists_bounded_degree_map z) b = 0

def polynomial_elimination_condition_61 : Prop :=
  ∀ (l : ℂ) (Λ : PeriodPairCorrespondence l) (z v : Fin 4 → ℂ) (t : ℂ) (b : GeneratedDegreeBound), admissible_complex_quadruple Λ (z + t • v) →
    HasDerivAt (fun s : ℂ => MvPolynomial.aeval (Λ.exists_bounded_degree_map (z + s • v)) b)
      (MvPolynomial.aeval (Λ.exists_bounded_degree_map (z + t • v)) (Λ.exists_monic_division_degree_bound v b)) t

def small_range_polynomial_specialization_condition : Prop :=
  ∀ (l : ℂ) (Λ : PeriodPairCorrespondence l) (p : Ideal GeneratedDegreeBound) (z v : Fin 4 → ℂ), z ∈ integral_matrix_candidates Λ p → v ∈ Stab Λ p →
    admissible_complex_quadruple Λ (z + v) → z + v ∈ integral_matrix_candidates Λ p

def polynomial_level_condition_4 : Prop :=
  ∀ (l : ℂ) (Λ : PeriodPairCorrespondence l) (p : Ideal GeneratedDegreeBound) (F : MvPolynomial (Fin 4) ℂ), F ≠ 0 → weierstrass_coordinate_hom F ∈ p →
    (integral_matrix_candidates Λ p).Nonempty → Stab Λ p ≠ ⊤

def polynomial_coordinate_condition_8 : Prop :=
  small_range_polynomial_system_hypothesis → ∀ (l : ℂ) (Λ : PeriodPairCorrespondence l) (i : Fin 4), (Λ.trace_mul_nilpotent_eq_zero i).Separable

def polynomial_relation_hypothesis_2 : Prop :=
  small_range_polynomial_system_hypothesis → ∀ (l : ℂ) (Λ : PeriodPairCorrespondence l) (p : Ideal GeneratedDegreeBound), p.IsPrime → derivation_commutator_identity Λ ≤ p →
    ∀ (i : Fin 4) (c : ℂ), definable_exists_coordinates i - MvPolynomial.C c ∈ p → ∀ v ∈ Stab Λ p, v i = 0

def polynomial_identity_property_1 : Prop :=
  ∀ (B : Type) [CommRing B] [Algebra ℂ B] (n : ℕ) (δ : Fin n → Derivation ℂ B B),
    (∀ i j b, δ i (δ j b) = δ j (δ i b)) → ∀ α : B →+* ℂ,
      ∃ Φ : B →+* MvPowerSeries (Fin n) ℂ, ∀ b, Φ b = derivation_taylor_series_2 δ α b

def graded_polynomial_condition : Prop :=
  ∀ (l : ℂ) (Λ : PeriodPairCorrespondence l) (F : MvPolynomial (Fin 4) ℂ) (D n : ℕ) (p : Ideal GeneratedDegreeBound)
    (J : Finset (Fin 4)) (Γ : Finset (Fin 4 → ℂ)) (p1 : Fin 4 → ℂ), (∀ i, F.degreeOf i < D) →
      ∀ b ∈ generated_degree_set Λ F D n p J Γ p1,
        b ∈ MvPolynomial.supported ℂ (lift_paired_indices J) ∧ b.totalDegree ≤ 12 * D

def polynomial_vanishing_condition_6 : Prop :=
  weierstrass_p_addition_formula → ∀ (l : ℂ) (Λ : PeriodPairCorrespondence l) (F : MvPolynomial (Fin 4) ℂ) (D n : ℕ) (p : Ideal GeneratedDegreeBound)
    (J : Finset (Fin 4)) (Γ : Finset (Fin 4 → ℂ)) (p1 : Fin 4 → ℂ) {m : ℕ}
    (u : Fin m → Fin 4 → ℂ), (∀ i, F.degreeOf i < D) → (∀ j, u j ∈ coordinate_subspace J) →
      (∀ γ ∈ Γ, γ ∈ coordinate_subspace J) → GeneralPosition_1 Λ p J Γ p1 →
        ∀ γ ∈ Γ, Ideal.span (series_of_degree_bound Λ u (p1 + γ) '' generated_degree_set Λ F D n p J Γ p1) =
          translated_series_ideal Λ F n p J Γ p1 u γ

def multivariate_polynomial_criterion_55 : Prop :=
  ∀ (l : ℂ) (Λ : PeriodPairCorrespondence l) (p : Ideal GeneratedDegreeBound), p.IsPrime →
    ∀ (J : Finset (Fin 4)) (Γ : Finset (Fin 4 → ℂ)), ∃ p1 : Fin 4 → ℂ, GeneralPosition_1 Λ p J Γ p1

def weighted_order_ge_of_translated_series_ideal : Prop :=
  ∀ (l : ℂ) (Λ : PeriodPairCorrespondence l) (F : MvPolynomial (Fin 4) ℂ) (T' r : ℕ) (p : Ideal GeneratedDegreeBound)
    (J : Finset (Fin 4)) (h : IsCompl (coordinate_subspace J) (Stab Λ p)) (Γ : Finset (Fin 4 → ℂ))
    (p1 : Fin 4 → ℂ) {m : ℕ} (u : Fin m → Fin 4 → ℂ),
    polynomial_level_ideal Λ F ((r + 1) * T') ≤ p → (∀ j : Fin m, (j : ℕ) < sig Λ h → u j ∈ Λ.adic_unit_subgroup.map (proj h)) →
    (∀ γ ∈ Γ, ∃ la ∈ Λ.CompatibleLieEmbedding, proj h la = γ) →
      ∀ γ ∈ Γ, ∀ f ∈ translated_series_ideal Λ F (r * T') p J Γ p1 u γ,
        (T' : ℕ∞) ≤ f.weightedOrder (wt (sig Λ h) T')

def polynomial_ideal_condition_2 : Prop :=
  period_growth_condition → small_range_polynomial_system_hypothesis → ∀ (l : ℂ) (Λ : PeriodPairCorrespondence l) (F : MvPolynomial (Fin 4) ℂ) (n c : ℕ) (p : Ideal GeneratedDegreeBound)
    (e : GeneratedDegreeBound) (J : Finset (Fin 4)) (h : IsCompl (coordinate_subspace J) (Stab Λ p)) (Γ : Finset (Fin 4 → ℂ))
    (p1 : Fin 4 → ℂ) {m : ℕ} (u : Fin m → Fin 4 → ℂ),
    p.IsPrime → derivation_commutator_identity Λ ≤ p → polynomial_level_ideal Λ F n ≤ p → e ∉ p → Ideal.span {e} * p ^ c ≤ polynomial_level_ideal Λ F n →
    (integral_matrix_candidates Λ p).Nonempty → m = J.card → (∀ j, u j ∈ coordinate_subspace J) → LinearIndependent ℂ u →
    (∀ γ ∈ Γ, ∃ la ∈ Λ.CompatibleLieEmbedding, proj h la = γ) → GeneralPosition_1 Λ p J Γ p1 →
      ∀ γ ∈ Γ, ∀ k : ℕ, power_series_ideal_1 m ^ (4 * c) ≤ translated_series_ideal Λ F n p J Γ p1 u γ ⊔ power_series_ideal_1 m ^ k

def mv_polynomial_derivative_bound : Prop :=
  small_range_polynomial_system_hypothesis → ∀ (l : ℂ) (Λ : PeriodPairCorrespondence l) (D T' c σ : ℕ) (J : Finset (Fin 4)) {m : ℕ}
    (u : Fin m → Fin 4 → ℂ) (Γ : Finset (Fin 4 → ℂ)) (p1 : Fin 4 → ℂ) (L : Set GeneratedDegreeBound),
    1 ≤ T' → m = J.card → σ ≤ m → (∀ j, u j ∈ coordinate_subspace J) → LinearIndependent ℂ u →
    (∀ γ ∈ Γ, γ ∈ coordinate_subspace J) → (∀ γ ∈ Γ, ∀ γ' ∈ Γ, γ - γ' ∈ coordinate_period_subgroup Λ J → γ = γ') →
    p1 ∈ coordinate_subspace J → (∀ γ ∈ Γ, ∀ i ∈ J, 2 * (p1 i + γ i) ∉ (Λ.eval_sum_elim_eq_algebra_map_mul i).lattice) →
    (∀ b ∈ L, b ∈ MvPolynomial.supported ℂ (lift_paired_indices J) ∧ b.totalDegree ≤ 12 * D) →
    (∀ γ ∈ Γ, (∀ f ∈ Ideal.span (series_of_degree_bound Λ u (p1 + γ) '' L),
        (T' : ℕ∞) ≤ f.weightedOrder (wt σ T')) ∧
      ∀ k : ℕ, power_series_ideal_1 m ^ (4 * c) ≤ Ideal.span (series_of_degree_bound Λ u (p1 + γ) '' L) ⊔ power_series_ideal_1 m ^ k) →
      Γ.card * T' ^ σ ≤ (144 * D) ^ m

def analytic_ball_bound_1 : Prop :=
  ∀ (l : ℂ) (Λ : PeriodPairCorrespondence l) (D : ℕ) (V : Submodule ℂ (Fin 4 → ℂ)), V ≠ ⊤ →
    (∀ β : ℂ, (∀ z ∈ Λ.L1.lattice, β * z ∈ Λ.L1.lattice) → ∃ k : ℤ, β = k) →
    (∀ (J : Finset (Fin 4)) (h : IsCompl (coordinate_subspace J) V) (Γ : Finset (Fin 4 → ℂ)),
      (∀ γ ∈ Γ, ∃ la ∈ Λ.CompatibleLieEmbedding, proj h la = γ) →
      (∀ γ ∈ Γ, ∀ γ' ∈ Γ, γ - γ' ∈ coordinate_period_subgroup Λ J → γ = γ') →
        Γ.card * ((144 * D) ^ 2 + 1) ^ sig Λ h ≤ (144 * D) ^ J.card) →
      Λ.N ≤ (144 * D) ^ 6


theorem half_constants_admissible {l : ℂ} (Λ : PeriodPairCorrespondence l) : admissible_complex_quadruple Λ (fun i => Λ.weierstrass_constants i / 2) := by
  intro i
  fin_cases i <;>
    simp [PeriodPairCorrespondence.weierstrass_constants, PeriodPairCorrespondence.eval_sum_elim_eq_algebra_map_mul, PeriodPair.ω₁_div_two_notMem_lattice,
      PeriodPair.ω₂_div_two_notMem_lattice]

theorem polynomial_level_ideal_mono {l : ℂ} (Λ : PeriodPairCorrespondence l) (F : MvPolynomial (Fin 4) ℂ) {n n' : ℕ} (hn : n ≤ n') :
    polynomial_level_ideal Λ F n ≤ polynomial_level_ideal Λ F n' := by
  refine sup_le_sup_left (Ideal.span_mono ?_) _
  rintro b ⟨κ, hκ, rfl⟩
  exact ⟨κ, hκ.trans hn, rfl⟩

def polynomial_extension_bound : Prop :=
  polynomial_differential_condition_3 → polynomial_differentiation_property_1 → polynomial_level_condition_4 → graded_polynomial_condition → polynomial_vanishing_condition_6 → multivariate_polynomial_criterion_55 → weighted_order_ge_of_translated_series_ideal → polynomial_ideal_condition_2 → mv_polynomial_derivative_bound → analytic_ball_bound_1 → small_range_polynomial_system_hypothesis → weierstrass_p_addition_formula → period_growth_condition → analytic_zero_locus_closedness

end

end residue_matrix_condition_6.WeierstrassPolynomials_1.Z
