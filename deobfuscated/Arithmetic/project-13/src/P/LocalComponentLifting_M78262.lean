import P.AdmissiblePairOfWeightNonpos_M74285
import P.LiftMonoBounds_M40786

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace w_arith.E.PrimePowerResidues
open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone
open w_arith.Pri_100 (Ari_100 hom_200 weight_pairing_of_twisted_conjugacy eval_append_rename_right finsum_over_fiber_eq_base_add_ite)

def residue_set_bound : Prop := ∀ {K : Type} [Field K] [CharZero K] {M : Fin_101.{0} K} {k m' R : ℕ}
    (z : ℕ → M.F) {r : ℝ},
  0 < k → 0 < m' → (∀ s, weighted_atlas_transform.is_bounded_integral_filtration (z s) R) → (∀ s, isi_100 (z s) = r) →
  ∃ (v : Fin k → ℕ) (E : weighted_atlas_transform.Data_1 M k), (∀ a, 1 ≤ v a ∧ v a ≤ k * m') ∧
    (∀ a, E.g a = cast_int_matrix K !![1, -(v a : ℤ); 0, 1]) ∧ (∀ a, E.z a = z (v a)) ∧ (∀ a, E.R a = R) ∧
    (𝔼 s : Fin (k * m'), dist (z (s + 1)) ((k : ℝ≥0)⁻¹ • E.exi_107.exi_113 (((s : ℕ) + 1 : ℕ), 1)) ^ 2) ≤
      r ^ 2 - isi_100 ((k : ℝ≥0)⁻¹ • E.exi_107.exi_113 (0, 1)) ^ 2 + 4 * r ^ 2 / k

section Defs
variable [K : Ari_100] {A : DenseRationalPlaceSystem} (d : SubspaceDegree A) (n a : ℕ)
def eventual_branched_fiber_bound (s : Sc) : ℝ≥0 := (8 * n * hom_200 s ^ (2 * a)).toNNReal
def scale_value (s : Sc) : ℝ := weight_pairing_of_twisted_conjugacy s + 2 / eventual_branched_fiber_bound n a s
def local_exponent_sum_sub_correction (s : Sc) : ℝ := hom_200 s ^ (2 * a + 2)
def exi_112 (s : Sc) : ℝ := eval_append_rename_right s ((4 * a + 4) * (n + 1) + 1)
def local_component_lifting (s : Sc) : ℝ := exi_112 n a s * s.lam / hom_200 s
abbrev size (s : Sc) (i : ℕ) : ℕ := s.hom_100 n 10 (3 * n + 51 - i)
structure BoundedAdjointLattice (s : Sc) : Prop where
  order : 1 ≤ n
  accuracy : 1 ≤ a
  exponent : (12 * a + 12) * (n + 1) + 9 ≤ K.al
  ok : Ari_100.AffineRelationSystem s
variable {n}
structure PairedFiltrationBreakpoints {s : Sc} (𝒮 : w_arith.Pri_100.Inv_100 A n 10 s) where
  D : ∀ p, CommonMeasureFamily (𝒮 p).W
  low : ∀ p, FiltrationBreakpoints (D p) (weight_pairing_of_twisted_conjugacy s) s.height_one_prime_weight
  high : ∀ p, FiltrationBreakpoints (D p) (scale_value n a s) s.height_one_prime_weight
  link : ∀ p j, (𝒮 p).T.G j = ((low p).G j).up n
variable {a} {s : Sc} {𝒮 : w_arith.Pri_100.Inv_100 A n 10 s} (T : PairedFiltrationBreakpoints a 𝒮)
structure RationalShadowApproximation (c : ProjectiveKobayashiChain n (size n s)) (I : Finset prime_measure_index) (u : A.M.F) (uo : ∀ p, (𝒮 p).W.M.F)
    (R B ς e δ : ℝ) : Prop where
  rat : IsRat d u R B
  mem : ∀ i < n, c.name i ∈ I
  fix : ∀ p, bou_100 (fin_110 I) (uo p)
  good : hol_101 ς fun p => dist (A.map_105 p.1 u) ((𝒮 p).exi_102 (uo p)) ≤ e ∧ UniformSectionFrameBounds (T.low p) c I δ (uo p)
def degree_height_condition (k j : ℕ) : Prop := ∃ y : ∀ p, ReductionCompatible (𝒮 p).W j, (∀ p, Eqv (y p)) ∧
  (hol_101 (9 * local_exponent_sum_sub_correction a s ^ k * exi_112 n a s) fun p =>
    observable_family_close (local_exponent_sum_sub_correction a s ^ k * √(hom_200 s * exi_112 n a s) * s.lam) (fun E => s.height_one_prime_weight • (T.low p).G j E) (y p) ∧
    observable_family_close (local_exponent_sum_sub_correction a s ^ k * √(hom_200 s * exi_112 n a s) * s.lam) (y p)
            (fun E => s.height_one_prime_weight • compare_local_measure_profiles (T.high p) (j - k) j E) ∧
    ∀ E, siegel_uniformization_1 E → isi_100 (exi_148 (y p E)) ≤ 2 * (local_exponent_sum_sub_correction a s ^ k * exi_112 n a s * s.lam)) ∧
  ∀ V, EncodingSizeBounds s n 10 V → (∀ ω, |(V ω : ℝ)| ≤ s.hom_100 n 10 (2 * n + 50 - k)) →
    ∃ u, IsRat d u (6 * local_exponent_sum_sub_correction a s ^ k * s.lam * hom_200 s ^ 2) (3 * local_exponent_sum_sub_correction a s ^ k * s.lam ^ 255) ∧
      w_arith.Pri_100.CompatibleReductionLift 𝒮 (9 * local_exponent_sum_sub_correction a s ^ k * exi_112 n a s) (local_exponent_sum_sub_correction a s ^ k * exi_112 n a s * s.lam) u
          (fun p => (y p).up n) V
end Defs

def residue_configuration_condition_1 : Prop := ∀ [Ari_100] {n a : ℕ} {s : Sc} [Pri_100.has_normalized_inverse_data (n : ℝ)] [Pri_100.has_normalized_inverse_data ((10 : ℕ) : ℝ)],
    BoundedAdjointLattice n a s →
  ∀ p : TupleClosureAxioms 10 s.J, RankLevelSizeBounds p.1 n s.height_one_prime_weight (nonnegative_scale_1 (scale_value n a s) s.height_one_prime_weight) (nonnegative_scale_3 (scale_value n a s) s.height_one_prime_weight) (hom_200 s) s.J ∧
    PrimeLocalAnalysis.HomogeneousEliminationData p.1 (weight_pairing_of_twisted_conjugacy s) s.height_one_prime_weight ∧ PrimeLocalAnalysis.HomogeneousEliminationData p.1 (scale_value n a s) s.height_one_prime_weight ∧ ((p.1 : ℕ) : ℝ) ^ n ≤
        s.hom_100 n 10 1

def finite_residue_condition : Prop := ∀ [Ari_100] {n a : ℕ} {s : Sc} [Pri_100.has_normalized_inverse_data (n : ℝ)] [Pri_100.has_normalized_inverse_data ((10 : ℕ) : ℝ)],
    BoundedAdjointLattice n a s →
  1 ≤ eventual_branched_fiber_bound n a s ∧ 202 * (eventual_branched_fiber_bound n a s : ℝ) ≤ local_exponent_sum_sub_correction a s ∧ hom_200 s ^ 6 ≤ exi_112 n a s ^ 3 * s.lam ∧
    local_exponent_sum_sub_correction a s ^ (n + 1) * √(hom_200 s * exi_112 n a s) = 1 ∧ n * (det_scaled_evaluations_eq_smul (scale_value n a s) - det_scaled_evaluations_eq_smul (weight_pairing_of_twisted_conjugacy s)) ≤
        eval_append_rename_right s a ^ 2 / 4 ∧
    n * det_scaled_evaluations_eq_smul (scale_value n a s) ≤ 1 ∧ (∀ k, 2 * (s.hom_100 n 10 k : ℝ) * s.J ^ 45 ≤ s.hom_100 n 10 (k + 1)) ∧
    400 * n * Real.log (size n s 0) ≤ hom_200 s ^ 2

def shadow_approximation_displacement_bound : Prop := ∀ [Ari_100] {A : DenseRationalPlaceSystem} {d : SubspaceDegree A} {C : ℝ} {n a : ℕ} {s : Sc}
    [Pri_100.has_normalized_inverse_data (n : ℝ)] [Pri_100.has_normalized_inverse_data ((10 : ℕ) : ℝ)] [Pri_100.has_normalized_inverse_data C]
  {𝒮 : w_arith.Pri_100.Inv_100 A n 10 s} (T : PairedFiltrationBreakpoints a 𝒮) {c : ProjectiveKobayashiChain n (size n s)} {I : Finset prime_measure_index}
  {u : A.M.F}
  {uo : ∀ p, (𝒮 p).W.M.F} {R B ς e δ : ℝ}, d.UniformBoxBounds C → BoundedAdjointLattice n a s →
      RationalShadowApproximation d T c I u uo R B ς e δ →
  R ≤ 2 * s.lam * hom_200 s ^ 2 → B ≤ s.J → isi_100 u ≤ 3 / 2 * s.lam * hom_200 s → c.name n ∉ I → ∀ i : Fin n,
  ∃ (Ψ : ℝ) (u' : A.M.F) (h_loc_2887 : ∀ p, (𝒮 p).W.M.F),
    RationalShadowApproximation d T c (insert (c.name n) I) u' h_loc_2887 (R + 4) (B + s.lam ^ 4) (ς + 2 * s.inu_100 3) (e + 5)
        (δ + 2) ∧
    isi_100 u' ^ 2 ≤ isi_100 u ^ 2 - Ψ + 23 * s.lam * hom_200 s ^ 2 ∧
    hol_101 (ς + 2 * s.inu_100 3) fun p => dist ((c.box i).g p.1 • uo p) (uo p) ≤ 3 * √Ψ + 2 * e + 5

def residue_finset_condition_1 : Prop := ∀ [Ari_100] {A : DenseRationalPlaceSystem} {d : SubspaceDegree A} {C : ℝ} {n a : ℕ} {s : Sc}
    [Pri_100.has_normalized_inverse_data (n : ℝ)] [Pri_100.has_normalized_inverse_data ((10 : ℕ) : ℝ)] [Pri_100.has_normalized_inverse_data C]
  {𝒮 : w_arith.Pri_100.Inv_100 A n 10 s} (T : PairedFiltrationBreakpoints a 𝒮), d.UniformBoxBounds C → BoundedAdjointLattice n a s →
  ∃ (c : ProjectiveKobayashiChain n (size n s)) (I : Finset prime_measure_index) (u : A.M.F) (uo : ∀ p, (𝒮 p).W.M.F),
    RationalShadowApproximation d T c I u uo (2 * s.lam * hom_200 s ^ 2) (s.lam ^ 5) (exi_112 n a s) (local_component_lifting n a s) (local_component_lifting n a s) ∧
        c.name n ∉ I ∧
    hol_101 (exi_112 n a s) fun p => ∀ i, dist ((c.box i).g p.1 • uo p) (uo p) ≤ 6 * local_component_lifting n a s

def finite_residue_set_condition : Prop := ∀ [Ari_100] {A : DenseRationalPlaceSystem} {d : SubspaceDegree A} {C : ℝ} {n a : ℕ} {s : Sc}
    [Pri_100.has_normalized_inverse_data (n : ℝ)] [Pri_100.has_normalized_inverse_data ((10 : ℕ) : ℝ)] [Pri_100.has_normalized_inverse_data C]
  {𝒮 : w_arith.Pri_100.Inv_100 A n 10 s} {Δ : Type} {k j Q : ℕ} [NeZero Q] {Z : characteristic_locus → Δ} {x : Δ → ZMod Q}
  {v : A.M.F} {R B ς e δ : ℝ} {b : ∀ p, (𝒮 p).W.M.F} {Y : ∀ p, ReductionCompatible (𝒮 p).W j}, d.UniformBoxBounds C →
      BoundedAdjointLattice n a s →
  1 ≤ k → k ≤ 2 * n + 50 → j ≤ n → Q ≤ size n s 0 → IsRat d v R B → R ≤ s.lam ^ 2 → B ≤ s.J →
  (∀ p, Moc_100 Z x (b p) j (2 * s.hom_100 n 10 k) s.J) → (∀ p, reduction_scale_condition Z x (b p) s.height_one_prime_weight (Y p)) →
  (hol_101 ς fun p => dist (A.map_105 p.1 v) ((𝒮 p).exi_102 (b p)) ≤ e ∧
      EquivariantAnalyticProjection Z x (b p) j (2 * s.hom_100 n 10 k) s.J δ) →
  (hol_101 (ς + 3 * s.inu_100 1) fun p => ∀ E, siegel_uniformization_1 E → isi_100 (exi_148 (Y p E)) ≤ e + δ + 5) ∧
  ∀ V, EncodingSizeBounds s n 10 V → (∀ ω, |(V ω : ℝ)| ≤ s.hom_100 n 10 k) →
    ∃ u, IsRat d u (R + s.lam * hom_200 s ^ 2 + 2) (B + s.lam ^ 138) ∧
      w_arith.Pri_100.CompatibleReductionLift 𝒮 (ς + 2 * s.inu_100 1) (e + δ + 4) u (fun p => (Y p).up n) V

def residue_sum_bound : Prop := ∀ [Ari_100] {A : DenseRationalPlaceSystem} {d : SubspaceDegree A} {C : ℝ} {n a : ℕ} {s : Sc}
    [Pri_100.has_normalized_inverse_data (n : ℝ)] [Pri_100.has_normalized_inverse_data ((10 : ℕ) : ℝ)] [Pri_100.has_normalized_inverse_data C]
  {𝒮 : w_arith.Pri_100.Inv_100 A n 10 s} {k j : ℕ} (B : Box (s.hom_100 n 10 k) (s.hom_100 n 10 1)) {θ : ℝ≥0}
  {v v' : A.M.F} {R D ς e : ℝ} {y y₄ : ∀ p, ReductionCompatible (𝒮 p).W (j + 1)} {y' : ∀ p, ReductionCompatible (𝒮 p).W j},
      d.UniformBoxBounds C →
  BoundedAdjointLattice n a s → 2 ≤ k → k ≤ 2 * n + 50 → j < n → θ ≤ 2 * s.lam → IsRat d v R D →
      IsRat d v' R D →
  3 * R ≤ s.lam ^ 2 → 3 * D ≤ s.J → 30 ≤ e → (∀ p, Eqv (y p) ∧ Eqv (y' p)) →
      (∀ p, reduction_step_compatible θ (y p) (y' p) (y₄ p)) →
  w_arith.Pri_100.CompatibleReductionLift 𝒮 ς e v (fun p => (y p).up n) (exists_uniform_adjoint_residual_bound B.X) →
      w_arith.Pri_100.CompatibleReductionLift 𝒮 ς e v' (fun p => (y' p).up n) (exists_uniform_adjoint_residual_bound B.Y) →
  ∃ (u : A.M.F) (b : ∀ p, (𝒮 p).W.M.F), IsRat d u (6 * R + 4 * s.lam * hom_200 s ^ 2)
      (6 * D + 2 * s.lam ^ 255) ∧
    (∀ p, bou_100 B.box_residue (b p)) ∧ hol_101 (2 * ς + s.inu_100 1) fun p =>
        dist (A.map_105 p.1 u) ((𝒮 p).exi_102 (b p)) ≤ 7 * e ∧
      (∀ E E₂, siegel_uniformization_1 (exi_114 E E₂) → isi_100 (exi_148 (reduction_comparison_term θ (y p) (y' p) E E₂)) ≤ 19 * e) ∧
      ∀ E : characteristic_locus → ZMod ((p.1 : ℕ) ^ n), siegel_uniformization_1 E → thi_100 (fun ω => E ω ≠ derivation_residue_set _ (exists_uniform_adjoint_residual_bound B.box_residue) ω) ≤
          s.J⁻¹ ^ 4 / 2 →
        dist (b p) ((y₄ p).up n E) ≤ 12 * e

def residue_count_condition : Prop := ∀ [Ari_100] {A : DenseRationalPlaceSystem} {d : SubspaceDegree A} {C : ℝ} {n a : ℕ} {s : Sc}
    [Pri_100.has_normalized_inverse_data (n : ℝ)] [Pri_100.has_normalized_inverse_data ((10 : ℕ) : ℝ)] [Pri_100.has_normalized_inverse_data C]
  {𝒮 : w_arith.Pri_100.Inv_100 A n 10 s} (T : PairedFiltrationBreakpoints a 𝒮), d.UniformBoxBounds C → BoundedAdjointLattice n a s →
  ∀ j ≤ n, degree_height_condition d T 0 j

def degree_height_successor_step : Prop := ∀ [Ari_100] {A : DenseRationalPlaceSystem} {d : SubspaceDegree A} {C : ℝ} {n a : ℕ} {s : Sc}
    [Pri_100.has_normalized_inverse_data (n : ℝ)] [Pri_100.has_normalized_inverse_data ((10 : ℕ) : ℝ)] [Pri_100.has_normalized_inverse_data C]
  {𝒮 : w_arith.Pri_100.Inv_100 A n 10 s} (T : PairedFiltrationBreakpoints a 𝒮), d.UniformBoxBounds C → BoundedAdjointLattice n a s →
  ∀ k j, k ≤ j → j < n → degree_height_condition d T k (j + 1) → degree_height_condition d T k j → degree_height_condition d T (k + 1) (j + 1)

def exists_rational_compatible_reduction_lift : Prop := ∀ [Ari_100] {A : DenseRationalPlaceSystem} {d : SubspaceDegree A} {C : ℝ} {n a : ℕ} {s : Sc}
    [Pri_100.has_normalized_inverse_data (n : ℝ)] [Pri_100.has_normalized_inverse_data ((10 : ℕ) : ℝ)] [Pri_100.has_normalized_inverse_data C]
  {𝒮 : w_arith.Pri_100.Inv_100 A n 10 s} (T : PairedFiltrationBreakpoints a 𝒮), d.UniformBoxBounds C → BoundedAdjointLattice n a s →
  ∀ j ≤ n, degree_height_condition d T j j → ∀ V : characteristic_locus → ℤ, EncodingSizeBounds s n 10 V → (∀ ω, |(V ω : ℝ)| ≤ s.hom_100 n 10 (ex n j)) →
  ∃ y, IsRat d y (hom_200 s + 1) (s.lam ^ 256) ∧
      w_arith.Pri_100.CompatibleReductionLift 𝒮 (eval_append_rename_right s a) (eval_append_rename_right s a) y (fun p => (𝒮 p).T.G j) V

end w_arith.E.PrimePowerResidues
