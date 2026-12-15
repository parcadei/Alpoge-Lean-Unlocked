import P.LocalComponentLifting_M78262
import P.Tower_M62188
import P.LiftMonoBounds_M40786
import P.MemSupMultiplesIff_M70776

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace w_arith.E.PrimeResidueEstimates
open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone
open Ari_102.PrimeLocalAnalysis.polynomial_point_condition (prime_ideal_extension_step scaled_pair_sum)
open w_arith.Pri_100 (Ari_100 hom_200 weight_pairing_of_twisted_conjugacy eval_append_rename_right finsum_over_fiber_eq_base_add_ite)
open w_arith.E.PrimePowerResidues (residue_model_condition_1)

def residue_index (n : ℕ) : ℕ := 84 * n + 94 + mem_sup_multiples_iff 2000 n

def prime_residue_condition_10 : Prop := ∀ {A : DenseRationalPlaceSystem} (d : SubspaceDegree A), d.UniformBoxBounds 2000 →
    ∀ (n : ℕ) (J t : ℝ), 0 < n →
  10 ^ 6 * ((mem_sup_multiples_iff 2000 n : ℝ) + 1) ^ 3 ≤ t → t ^ (residue_index n * 530) ≤ J →
      5 * (2 * Real.log J + 4) ^ n ≤ √t →
  Pri_100.moment_bound_condition d (fun p _ _ _ 𝒥 => Pri_101.moment_admissibility (p := p) 𝒥) n 10 2 (residue_index n)
      (residue_index n * 530) J t

def exists_balanced_sum_decomposition (t : ℝ) : ℕ := ⌈t ^ 7⌉₊
def equivariant_prime_family_bound {k : ℕ} (v : Fin k) : ℝ≥0 := if (v : ℕ) < 2 then 1 else 1 / 2
def lie_word_functional_of_graph_condition (t : ℝ) : ℝ≥0 := 2 + exists_balanced_sum_decomposition t / 2
def residue_scale_1 (η l : ℝ) : ℝ := lo η l * (specialize_at_vanishing_parameter η l - lo η l)
def scale_weight_2 (η l : ℝ) (j : ℕ) : ℝ := lo η l * √((2 * j + 1) * det_scaled_evaluations_eq_smul η)
def prime_weight_parameter (t η l ν e r : ℝ) : ℝ := residue_scale_1 η l / (ν - 1) + 4 * e + exists_balanced_sum_decomposition t * e ^ 2 / ν + r *
    (exists_balanced_sum_decomposition t + 2)
def real_residue_estimate (t : ℝ) : ℝ := t⁻¹ ^ 5 / √t

structure FiniteMeasureScaleBounds (p n : ℕ) (t η l : ℝ) : Prop where
  par : PrimeLocalAnalysis.HomogeneousEliminationData p η l
  width : η = t⁻¹ ^ 2
  exi_138 : 10 ^ 6 ≤ t
  order : (n : ℝ) ≤ t
  pow : t ^ 20 ≤ l

section Prime
variable {p : ℕ} [Fact p.Prime] [NeZero p]

def prime_sequence_bound (V : prime_measure_space_2 p) (t η l ν : ℝ) (q : ℤ → V.M.F) : Prop :=
  ∀ σ, isi_100 (q σ) = ν ∧ (q σ).mul_volume_ball_le_lintegral_of_circle_average = 0 ∧
  ∀ g, g = int_109 p (fun v : Fin ⌈l⌉₊ => ((v : ℕ) : ℤ) + 1) (fun v => q (((v : ℕ) : ℤ) + 1)) σ →
    (⌈l⌉₊ * ν) ^ 2 - 2 * ⌈l⌉₊ * residue_scale_1 η l ≤ isi_100 g ^ 2 ∧ dist g ((⌈l⌉₊ : ℝ≥0) • q σ) ≤ 3 * l / t

def exists_branched_fibers_and_pullback {W : prime_measure_space_2 p} {n : ℕ} {l η : ℝ} (T : Tow_100 W n l η) (j : ℕ) (E₁ E₂ : characteristic_locus → ZMod (p ^ n))
    (σ : ℤ) : W.M.F :=
  scaled_pair_sum T j 1 (homogeneous_gluing_base_change E₁ E₂ σ) E₂
end Prime

def scale_residue_class_condition : Prop := ∀ {p : ℕ} [Fact p.Prime] [NeZero p] {V : prime_measure_space_2 p} (x y : V.M.F)
    (e c : ℝ), dist y x ≤ e →
  0 < c → c / 2 + e ≤ isi_100 x → isi_100 y / 2 - e ^ 2 / c ≤ isi_100 x - dist ((1 / 2 : ℝ≥0) • y) x

def ScalarExtensionEstimates : Prop := ∀ {p : ℕ} [Fact p.Prime] [NeZero p] {V : prime_measure_space_2 p} {n : ℕ} {t η l ν : ℝ}
    {q : ℤ → V.M.F},
  FiniteMeasureScaleBounds p n t η l → 2 ≤ ν → prime_sequence_bound V t η l ν q → ∃ (γ : ℤ → V.M.F) (μ : ℝ), ∀ σ, isi_100 (γ σ) = μ ∧
    dist (γ σ) (q σ) ≤ 3 / t ∧ ∀ a : Fin (exists_balanced_sum_decomposition t + 2) → V.M.F, (∀ v, (a v).mul_volume_ball_le_lintegral_of_circle_average = 0) →
      μ * (∑ v, (μ - dist (a v) (γ (prime_ideal_extension_step _ v))) - residue_scale_1 η l / (ν - 1)) ≤
          matrix_family_bilinear_form (int_109 p (prime_ideal_extension_step _) a σ) (γ σ)

def admissible_scale_prime_residue_condition : Prop := ∀ {p : ℕ} [Fact p.Prime] [NeZero p] {V : prime_measure_space_2 p} {n : ℕ}
    {t η l ν r e r₀ : ℝ} {q : ℤ → V.M.F}
  (y a : Fin (exists_balanced_sum_decomposition t + 2) → V.M.F) (σ : ℤ), FiniteMeasureScaleBounds p n t η l → 10 ≤ ν → prime_sequence_bound V t η l ν q →
      e ≤ ν / 5 →
  (∀ v, isi_100 (y v) = r ∧ dist (y v) (q (prime_ideal_extension_step _ v)) ≤ e - 1 ∧ (a v).mul_volume_ball_le_lintegral_of_circle_average = 0 ∧
      dist (a v) (equivariant_prime_family_bound v • y v) ≤ r₀) →
  ∑ v, isi_100 (a v) - isi_100 (int_109 p (prime_ideal_extension_step _) a σ) ≤ prime_weight_parameter t η l ν e (2 * r₀)

def residue_class_bound_1 : Prop := ∀ {p : ℕ} [Fact p.Prime] [NeZero p] {V : prime_measure_space_2 p} {k : ℕ}
    (z : Fin (k + 2) → V.M.F) (r : ℝ)
  (σ : ℤ), k + 2 ≤ p → (∀ v : Fin (k + 2), 2 ≤ (v : ℕ) → isi_100 (z v) ≤ r) →
      dist (int_109 p (prime_ideal_extension_step _) z σ) (z 0 ⊞₂ z 1) ≤ k * r

def binary_value_condition_2 : Prop := ∀ {p : ℕ} [Fact p.Prime] [NeZero p] {OrbitChartFamily : prime_measure_space_2 p} {n j : ℕ} {t η l : ℝ}
    (S : EquivariantResidueModel OrbitChartFamily n l η)
  {E₁ E₂ : characteristic_locus → ZMod (p ^ n)}, FiniteMeasureScaleBounds p n t η l → j < n → siegel_uniformization_1 (exi_114 E₁ E₂) →
  prime_sequence_bound S.W t η l (scale_weight_2 η l j) (exists_branched_fibers_and_pullback S.T j E₁ E₂) ∧
    prime_sequence_bound OrbitChartFamily t η l (scale_weight_2 η l j) fun σ => S.exi_102 (exists_branched_fibers_and_pullback S.T j E₁ E₂ σ)

def residue_class_compatibility : Prop := ∀ {p : ℕ} [Fact p.Prime] [NeZero p] {OrbitChartFamily : prime_measure_space_2 p} {n j : ℕ} {η l : ℝ}
    (S : EquivariantResidueModel OrbitChartFamily n l η),
  PrimeLocalAnalysis.HomogeneousEliminationData p η l → residue_model_condition_1 S → j < n → Le (S.T.G j) (S.T.G (j + 1)) ∧
    (EquivariantFiltrationAssignment fun E => S.T.G (j + 1) E ⊞₂ S.T.G j E) ∧
    Le (fun E => S.T.G (j + 1) E ⊞₂ S.T.G j E) fun E => S.T.G (j + 1) E ⊞₂ S.T.G j E

def scale_prime_residue_condition : Prop := ∀ {p : ℕ} [Fact p.Prime] [NeZero p] {OrbitChartFamily : prime_measure_space_2 p} {n j : ℕ} {η l : ℝ}
    (S : EquivariantResidueModel OrbitChartFamily n l η)
  {E₁ E₂ : characteristic_locus → ZMod (p ^ n)} (σ : ℤ), PrimeLocalAnalysis.HomogeneousEliminationData p η l → residue_model_condition_1 S → j < n →
      siegel_uniformization_1 (exi_114 E₁ E₂) →
  matrix_family_bilinear_form (exists_branched_fibers_and_pullback S.T j E₁ E₂ σ) (exists_branched_fibers_and_pullback S.T j E₁ E₂ 0 ⊞₂ exists_branched_fibers_and_pullback S.T j E₁ E₂ (-1)) =
           2 * scale_weight_2 η l j ^ 2 - lo η l ^ 2 * det_scaled_evaluations_eq_smul η ∧
    dist (exists_branched_fibers_and_pullback S.T j E₁ E₂ 0 ⊞₂ exists_branched_fibers_and_pullback S.T j E₁ E₂ (-1)) ((2 : ℝ≥0) • exists_branched_fibers_and_pullback S.T j E₁ E₂ σ) ^ 2 =
        2 * lo η l ^ 2 * det_scaled_evaluations_eq_smul η

def subspace_condition : Prop := ∀ {p : ℕ} [Fact p.Prime] [NeZero p] {OrbitChartFamily : prime_measure_space_2 p} {n j : ℕ} {t η l : ℝ}
    (S : EquivariantResidueModel OrbitChartFamily n l η)
  {E₁ E₂ : characteristic_locus → ZMod (p ^ n)} (σ : ℤ), FiniteMeasureScaleBounds p n t η l → residue_model_condition_1 S → j < n → siegel_uniformization_1 (exi_114 E₁ E₂) →
  dist ((lie_word_functional_of_graph_condition t)⁻¹ • int_109 p (prime_ideal_extension_step (exists_balanced_sum_decomposition t + 2)) (fun v => equivariant_prime_family_bound v • exists_branched_fibers_and_pullback S.T j E₁ E₂ (prime_ideal_extension_step _ v)) σ)
    (exists_branched_fibers_and_pullback S.T j E₁ E₂ σ) ≤ 3 * lo η l * (real_residue_estimate t + t⁻¹ ^ 8)

def prime_residue_hypothesis_8 : Prop := ∀ {p n j : ℕ} {t η l ε : ℝ}, FiniteMeasureScaleBounds p n t η l → j < n → 0 ≤ ε → ε ≤
    2 * t⁻¹ ^ 5 →
  10 ≤ scale_weight_2 η l j ∧ lo η l * ε + 6 ≤ scale_weight_2 η l j / 5 ∧
    (scale_weight_2 η l j + lo η l * ε + 14) * prime_weight_parameter t η l (scale_weight_2 η l j) (lo η l * ε + 6) 9 ≤
      (1 + 3 / √t) * lo η l ^ 2 * det_scaled_evaluations_eq_smul η

structure AdmissibleScale [K : Ari_100] (n : ℕ) (s : Sc) : Prop where
  order : 1 ≤ n
  exponent : 20 ≤ K.al
  ok : Ari_100.AffineRelationSystem s

def finite_measure_bounds_of_admissible_scale : Prop := ∀ [Ari_100] {n : ℕ} {s : Sc} [Pri_100.has_normalized_inverse_data (n : ℝ)] [Pri_100.has_normalized_inverse_data ((10 : ℕ) : ℝ)],
    AdmissibleScale n s →
  ∀ p : TupleClosureAxioms 10 s.J, FiniteMeasureScaleBounds p.1 n (hom_200 s) (weight_pairing_of_twisted_conjugacy s) s.lam

def weighted_residue_bound_2 : Prop := ∀ [Ari_100] {A : DenseRationalPlaceSystem} {d : SubspaceDegree A} {C : ℝ} {n j : ℕ} {s : Sc}
    [Pri_100.has_normalized_inverse_data (n : ℝ)]
  [Pri_100.has_normalized_inverse_data ((10 : ℕ) : ℝ)] [Pri_100.has_normalized_inverse_data C] {𝒮 : w_arith.Pri_100.Inv_100 A n 10 s} {ε₁ ε₂ D₁ D₂ : ℝ}
  (U : w_arith.Pri_100.ResidueDerivationData d 𝒮 j (exists_balanced_sum_decomposition (hom_200 s) + 2) 1 ε₁ ε₂ D₁ D₂), d.UniformBoxBounds C →
      AdmissibleScale n s → j < n →
  D₁ ≤ s.J ^ 2 / 2 → D₂ ≤ s.J ^ 2 / 2 → ∃ (y z : Fin (exists_balanced_sum_decomposition (hom_200 s) + 2) → A.M.F) (R : ℕ) (r : ℝ),
      (R : ℝ) ≤ s.lam ^ 2 ∧
    (∀ v, A.type_a_weight_parity_condition (z v) ∧ weighted_atlas_transform.is_bounded_integral_filtration (z v) R ∧ |(z v).mul_volume_ball_le_lintegral_of_circle_average| ≤ 2 ∧ isi_100 (y v) = r ∧
        dist (z v) (equivariant_prime_family_bound v • y v) ≤ 2 ∧
      dist (z v).exists_maximal_ideal_of_valuation (equivariant_prime_family_bound v • y v) ≤ 2) ∧
    ∑ v, d.D (z v) ≤ lie_word_functional_of_graph_condition (hom_200 s) * (lo (weight_pairing_of_twisted_conjugacy s) s.lam * (D₁ + D₂ + s.lam ^ 5)) ∧
    hol_101 (ε₁ + ε₂ + s.inu_100 1) fun p => ∀ v,
      dist (A.map_105 p.1 (y v)) ((𝒮 p).exi_102 (U.x p v)) ≤ lo (weight_pairing_of_twisted_conjugacy s) s.lam * (ε₁ + ε₂) + 5

def affine_chart_condition : Prop := ∀ [Ari_100] {A : DenseRationalPlaceSystem} {d : SubspaceDegree A} {C : ℝ} {s : Sc}
    [Pri_100.has_normalized_inverse_data ((10 : ℕ) : ℝ)] [Pri_100.has_normalized_inverse_data C]
  {k : ℕ} (z : Fin k → A.M.F) (R Q : ℕ) (hf : ∀ v, A.type_a_weight_parity_condition (z v)) (hz : ∀ v, weighted_atlas_transform.is_bounded_integral_filtration (z v) R),
      d.UniformBoxBounds C →
  Ari_100.AffineRelationSystem s → 1 ≤ Q → (k : ℝ) ≤ s.lam → (R : ℝ) ≤ s.lam ^ 2 → Real.log Q ≤ 2 * s.J → ∑ v, d.D (z v) ≤
      s.J ^ 4 →
  hol_101 (2 * s.inu_100 1) fun p : TupleClosureAxioms 10 s.J => ∀ x : Fin k → (A.res p.1).M.F,
    dist (A.map_105 p.1 ((polynomial_point_condition.integral_tuple_of_filtration z R hf hz).exi_113 (eventually_bounded_family_relation_of_mem_adjoin (Q, 1))))
      (int_109 (K := AlgebraicClosure (ZMod p.1)) p.1 (prime_ideal_extension_step k) x Q) ≤ ∑ v,
               dist (A.map_105 p.1 (z v)) (x v) + 1

def admissible_scale_modular_relation_condition : Prop := ∀ [Ari_100] {A : DenseRationalPlaceSystem} {d : SubspaceDegree A} {C : ℝ} {n j Q : ℕ} {s : Sc}
    [Pri_100.has_normalized_inverse_data (n : ℝ)]
  [Pri_100.has_normalized_inverse_data ((10 : ℕ) : ℝ)] [Pri_100.has_normalized_inverse_data C] {𝒮 : w_arith.Pri_100.Inv_100 A n 10 s} {ε₁ ε₂ D₁ D₂ : ℝ}
  (U : w_arith.Pri_100.ResidueDerivationData d 𝒮 j (exists_balanced_sum_decomposition (hom_200 s) + 2) 1 ε₁ ε₂ D₁ D₂), d.UniformBoxBounds C → AdmissibleScale n s →
      j < n → 1 ≤ Q →
  Real.log Q ≤ 2 * s.J → ε₁ ≤ eval_append_rename_right s 5 → ε₂ ≤ eval_append_rename_right s 5 → D₁ ≤ s.J ^ 2 / 2 → D₂ ≤ s.J ^ 2 / 2 → ∃ h,
    IsRat d h (s.lam ^ 4) (lie_word_functional_of_graph_condition (hom_200 s) * lo (weight_pairing_of_twisted_conjugacy s) s.lam *
        (D₁ + D₂ + finsum_over_fiber_eq_base_add_ite s * Real.log Q + s.lam ^ 21)) ∧
    hol_101 (ε₁ + ε₂ + 3 * s.inu_100 1) fun p => dist (A.map_105 p.1 h)
      ((𝒮 p).exi_102 (int_109 p.1 (prime_ideal_extension_step _) (fun v => equivariant_prime_family_bound v • U.x p v) Q)) ≤
          lie_word_functional_of_graph_condition (hom_200 s) * (lo (weight_pairing_of_twisted_conjugacy s) s.lam * (ε₁ + ε₂) + 14)

def admissible_scale_prime_congruence_condition : Prop := ∀ [Ari_100] {A : DenseRationalPlaceSystem} {d : SubspaceDegree A} {C : ℝ} {n j Q : ℕ} {s : Sc}
    [Pri_100.has_normalized_inverse_data (n : ℝ)]
  [Pri_100.has_normalized_inverse_data ((10 : ℕ) : ℝ)] [Pri_100.has_normalized_inverse_data C] {𝒮 : w_arith.Pri_100.Inv_100 A n 10 s} {ε₁ ε₂ D₁ D₂ : ℝ}
  (U : w_arith.Pri_100.ResidueDerivationData d 𝒮 j (exists_balanced_sum_decomposition (hom_200 s) + 2) 1 ε₁ ε₂ D₁ D₂), d.UniformBoxBounds C → AdmissibleScale n s →
  (∀ p, residue_model_condition_1 (𝒮 p)) → j < n → 1 ≤ Q → Real.log Q ≤ 2 * s.J → ε₁ ≤ eval_append_rename_right s 5 → ε₂ ≤ eval_append_rename_right s 5 → D₁ ≤
      s.J ^ 2 / 2 →
  D₂ ≤ s.J ^ 2 / 2 → ∃ w, IsRat d w (s.lam ^ 4) (D₁ + D₂ + finsum_over_fiber_eq_base_add_ite s * Real.log Q + s.lam ^ 21) ∧
    hol_101 (ε₁ + ε₂ + 3 * s.inu_100 1) fun p => dist (A.map_105 p.1 w) ((𝒮 p).exi_102
      ((𝒮 p).T.EquivariantPeriodMap j 1 (homogeneous_gluing_base_change (U.E₁ p) (U.E₂ p) Q) ⊞₂ (𝒮 p).T.G j (U.E₂ p))) ≤
          ε₁ + ε₂ + 7 / 2 * real_residue_estimate (hom_200 s)

def residue_field_condition : Prop := ∀ [Ari_100] {A : DenseRationalPlaceSystem} {d : SubspaceDegree A} {C : ℝ} {n j : ℕ} {s : Sc}
    [Pri_100.has_normalized_inverse_data (n : ℝ)]
  [Pri_100.has_normalized_inverse_data ((10 : ℕ) : ℝ)] [Pri_100.has_normalized_inverse_data C] (𝒮 : w_arith.Pri_100.Inv_100 A n 10 s) (z ε₁ ε₂ D₁ D₂ : ℝ),
      d.UniformBoxBounds C →
  AdmissibleScale n s → (∀ p, residue_model_condition_1 (𝒮 p)) → j < n → 30 * s.FinitePlacePairing n 10 ≤ z → z ≤ 2 * s.J → ε₁ ≤ eval_append_rename_right s 5 →
      ε₂ ≤ eval_append_rename_right s 5 →
  D₁ ≤ s.J ^ 2 / 2 → D₂ ≤ s.J ^ 2 / 2 →
  w_arith.Pri_100.siegel_family_estimate d 𝒮 (fun p => (𝒮 p).T.G (j + 1)) (z / 2 + s.FinitePlacePairing n 10) ε₁ D₁ →
  w_arith.Pri_100.siegel_family_estimate d 𝒮 (fun p => (𝒮 p).T.G j) (z - Real.log (nat_floor_exp_half z)) ε₂ D₂ →
  w_arith.Pri_100.siegel_family_estimate d 𝒮 (fun p => (𝒮 p).T.G (j + 1)) z (ε₁ + ε₂ + 4 * real_residue_estimate (hom_200 s))
    (D₁ + D₂ + finsum_over_fiber_eq_base_add_ite s * Real.log (nat_floor_exp_half z) + s.lam ^ 219)

def prime_residue_hypothesis_for_admissible_scale : Prop := ∀ [K : Ari_100] {A : DenseRationalPlaceSystem} {d : SubspaceDegree A} {C : ℝ} {n : ℕ} {s : Sc}
    [Pri_100.has_normalized_inverse_data (n : ℝ)]
  [Pri_100.has_normalized_inverse_data ((10 : ℕ) : ℝ)] [Pri_100.has_normalized_inverse_data C] (𝒮 : w_arith.Pri_100.Inv_100 A n 10 s), d.UniformBoxBounds C →
      PrimePowerResidues.BoundedAdjointLattice n 6 s →
  (∀ p, residue_model_condition_1 (𝒮 p)) → ∀ j ≤ n, ∀ z : ℝ, s.FinitePlacePairing n 10 ≤ z → z ≤ 30 * s.FinitePlacePairing n 10 →
  w_arith.Pri_100.siegel_family_estimate d 𝒮 (fun p => (𝒮 p).T.G j) z (2 * eval_append_rename_right s 6) (s.lam ^ 256)

def residue_prime_bound_1 : Prop := ∀ [K : Ari_100] {A : DenseRationalPlaceSystem} {d : SubspaceDegree A} {C : ℝ} {n : ℕ} {s : Sc}
    [Pri_100.has_normalized_inverse_data (n : ℝ)]
  [Pri_100.has_normalized_inverse_data ((10 : ℕ) : ℝ)] [Pri_100.has_normalized_inverse_data C] (𝒮 : w_arith.Pri_100.Inv_100 A n 10 s), d.UniformBoxBounds C →
      PrimePowerResidues.BoundedAdjointLattice n 6 s →
  (∀ p, residue_model_condition_1 (𝒮 p)) → 5 * (2 * Real.log s.J + 4) ^ n ≤ √(hom_200 s) → ∀ j ≤ n, ∀ z : ℝ,
      10 * s.FinitePlacePairing n 10 ≤ z →
  z ≤ 2 * s.J → w_arith.Pri_100.siegel_family_estimate d 𝒮 (fun p => (𝒮 p).T.G j) z
    ((5 * (2 * Real.log s.J + 4) ^ j - 4) * real_residue_estimate (hom_200 s))
    (finsum_over_fiber_eq_base_add_ite s * j * z + (2 * (2 * Real.log s.J + 4) ^ j - 1) * s.lam ^ 256)

def residue_estimate_transfer : Prop := ScalarExtensionEstimates → scale_residue_class_condition → admissible_scale_prime_residue_condition
def modular_prime_bound_1 : Prop := residue_class_compatibility → scale_prime_residue_condition
def prime_residue_comparison_1 : Prop := ScalarExtensionEstimates → scale_residue_class_condition → residue_class_bound_1 → binary_value_condition_2 → scale_prime_residue_condition → subspace_condition
def prime_residue_reduction_1 : Prop := finite_measure_bounds_of_admissible_scale → weighted_residue_bound_2 → affine_chart_condition → binary_value_condition_2 → admissible_scale_prime_residue_condition → prime_residue_hypothesis_8 →
    admissible_scale_modular_relation_condition
def prime_residue_implication : Prop := finite_measure_bounds_of_admissible_scale → admissible_scale_modular_relation_condition → subspace_condition → admissible_scale_prime_congruence_condition
def residue_field_of_prime_congruence : Prop := admissible_scale_prime_congruence_condition → residue_field_condition
def admissible_scale_prime_residue_criterion : Prop :=
  PrimePowerResidues.residue_configuration_condition_1 → PrimePowerResidues.residue_count_condition → PrimePowerResidues.degree_height_successor_step → PrimePowerResidues.exists_rational_compatible_reduction_lift → prime_residue_hypothesis_for_admissible_scale
def residue_prime_bound_of_residue_conditions : Prop := prime_residue_hypothesis_for_admissible_scale → residue_field_condition → residue_prime_bound_1

theorem modular_compatibility_estimate (num : PrimePowerResidues.residue_configuration_condition_1) (zero : PrimePowerResidues.residue_count_condition) (succ : PrimePowerResidues.degree_height_successor_step)
    (small : PrimePowerResidues.exists_rational_compatible_reduction_lift) (mat_110 : scale_residue_class_condition) (test : ScalarExtensionEstimates) (two : residue_class_bound_1)
    (lines : binary_value_condition_2)
    (cons : residue_class_compatibility) (h_arg_13399 : prime_residue_hypothesis_8) (log_terms_le_fractional_powers : finite_measure_bounds_of_admissible_scale) (filtration_pair_component : weighted_residue_bound_2)
    (red : affine_chart_condition)
    (local_derivation_defect : residue_estimate_transfer) (basis_residue_pair_sum : modular_prime_bound_1) (polynomial_and_ideal_conditions : prime_residue_comparison_1) (has_100 : prime_residue_reduction_1)
    (fibre : prime_residue_implication)
    (homogeneous_span_bound_of_nullstellensatz : residue_field_of_prime_congruence) (least : admissible_scale_prime_residue_criterion) (sizes : residue_prime_bound_of_residue_conditions) : residue_prime_bound_1 :=
  sizes (least num zero succ small) (homogeneous_span_bound_of_nullstellensatz
      (fibre log_terms_le_fractional_powers (has_100 log_terms_le_fractional_powers filtration_pair_component red lines (local_derivation_defect test mat_110) h_arg_13399)
    (polynomial_and_ideal_conditions test mat_110 two lines (basis_residue_pair_sum cons))))

end w_arith.E.PrimeResidueEstimates
