module
public import P.InvariantSiegelFamily_M88393
public import P.EvalAppendRenameRight_M50171
public import P.InvariantSiegelFamily_M50577
public import P.CoprimeSumHypotheses_M25581

@[expose] public section
open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Ari_102.PrimeLocalAnalysis
variable [w_arith.Pri_100.Ari_100]
open MetricCone
variable {A : DenseRationalPlaceSystem} (d : SubspaceDegree A) (n C₀ : ℕ)
def _root_.w_arith.Pri_100.residue_measure_condition_2 (j a c : ℕ) : Prop := ∀ᶠ s : Sc in w_arith.Pri_100.valuation_bound_of_canonical_data, ∀ (𝒮 : w_arith.Pri_100.Inv_100 A n C₀ s) (V : characteristic_locus → ℤ), EncodingSizeBounds s n C₀ V →
  (∀ ω, |(V ω : ℝ)| ≤ s.hom_100 n C₀ (ex n j)) →
  ∃ y, IsRat d y ((w_arith.Pri_100.hom_200 s) + 1) (s.lam ^ c) ∧ w_arith.Pri_100.CompatibleReductionLift 𝒮 ((w_arith.Pri_100.eval_append_rename_right s) a) ((w_arith.Pri_100.eval_append_rename_right s) a) y (fun p => (𝒮 p).T.G j) V
variable {n C₀}
structure _root_.w_arith.Pri_100.SupportedRationalLift {s : Sc} (𝒮 : w_arith.Pri_100.Inv_100 A n C₀ s) {j : ℕ} (B : modular_scale_family s n C₀ j) (G : A.M.F) (ε D : ℝ) : Prop where
  rat : IsRat d G ((w_arith.Pri_100.hom_200 s) + 1) D
  lift : w_arith.Pri_100.CompatibleReductionLift 𝒮 ε ε G (fun p => (𝒮 p).T.G j) (exists_uniform_adjoint_residual_bound B.Y)
  off : ∃ I, supported_on_variables I G ∧ sum_sq_norm_inner_matrix_mul_vec_eq (s.hom_100 n C₀ (ex n j + 1)) B.prime_level ∉ I
structure _root_.w_arith.Pri_100.RationalShadowApproximation {s : Sc} (𝒮 : w_arith.Pri_100.Inv_100 A n C₀ s) {j : ℕ} (B : modular_scale_family s n C₀ j) (y : A.M.F) (R D ε : ℝ) : Prop where
  rat : IsRat d y R D
  dist_map_le : dist y (filtration_level_condition_bounded_filtration_map B.X y) ≤ s.inu_100 2
  shadow : hol_101 ε fun p => ∃ yo, HomogeneousMonomialCircuit (𝒮 p).T j (ε * s.lam) yo ∧ filtration_level_condition (yo B.X) R ∧
    dist (A.map_105 p.1 y) ((𝒮 p).exi_102 (yo B.X)) ≤ ε * s.lam
def _root_.w_arith.Pri_100.TranslatedFrame {s : Sc} {j : ℕ} (B : modular_scale_family s n C₀ j) (y G : A.M.F) (ς e : ℝ) : Prop :=
  hol_101 ς fun p : TupleClosureAxioms C₀ s.J => dist (B.g p.1 • (A.map_105 p.1 y ⊞₂ nonnegative_scale_3 (w_arith.Pri_100.weight_pairing_of_twisted_conjugacy s) s.lam • A.map_105 p.1 G))
    (A.map_105 p.1 y ⊞₂ nonnegative_scale_3 (w_arith.Pri_100.weight_pairing_of_twisted_conjugacy s) s.lam • A.map_105 p.1 G) ≤ e
variable (n C₀)
def _root_.w_arith.Pri_100.LieFactorIsomorphism (j a c : ℕ) : Prop := ∀ᶠ s : Sc in w_arith.Pri_100.valuation_bound_of_canonical_data, ∀ 𝒮 : w_arith.Pri_100.Inv_100 A n C₀ s, ∃ (l : ℕ) (y : A.M.F),
  IsRat d y (s.lam ^ 3) (s.lam ^ c) ∧ hol_101 ((w_arith.Pri_100.eval_append_rename_right s) a) fun p => ∃ yo, HomogeneousMonomialCircuit (𝒮 p).T j ((w_arith.Pri_100.eval_append_rename_right s) a * s.lam) yo ∧
    EquivariantAnalyticProjection (𝒮 p).T s j ((w_arith.Pri_100.eval_append_rename_right s) a * s.lam) (s.hom_100 n C₀ (ex n j)) yo ∧
    dist (A.map_105 p.1 y) ((𝒮 p).exi_102 (yo (exists_geometric_bound_of_generators (s.hom_100 n C₀ (ex n j + 1)) l))) ≤ (w_arith.Pri_100.eval_append_rename_right s) a * s.lam
def _root_.w_arith.Pri_100.triple_place_condition (j a c : ℕ) : Prop := ∀ᶠ s : Sc in w_arith.Pri_100.valuation_bound_of_canonical_data, ∀ 𝒮 : w_arith.Pri_100.Inv_100 A n C₀ s, ∃ (l : ℕ) (y : A.M.F),
  IsRat d y (s.lam ^ 4) (s.lam ^ c) ∧ hol_101 ((w_arith.Pri_100.eval_append_rename_right s) a) fun p => ∃ yh, AdjointInvariantProjector (𝒮 p).T j ((w_arith.Pri_100.eval_append_rename_right s) a * s.lam) yh ∧
    ∀ E, prime_power_residue_family_condition s E (exists_uniform_adjoint_residual_bound (exists_geometric_bound_of_generators (s.hom_100 n C₀ (ex n (j + 1) + 1)) l)) →
      dist (A.map_105 p.1 y) ((𝒮 p).exi_102 (yh E)) ≤ (w_arith.Pri_100.eval_append_rename_right s) a * s.lam
def _root_.w_arith.Pri_100.CoprimeSumHypotheses (j a c : ℕ) : Prop := ∀ᶠ s : Sc in w_arith.Pri_100.valuation_bound_of_canonical_data, ∀ 𝒮 : w_arith.Pri_100.Inv_100 A n C₀ s, ∃ (l : ℕ) (y : A.M.F),
  IsRat d y (s.lam ^ 5) (s.lam ^ c) ∧
    w_arith.Pri_100.CompatibleReductionLift 𝒮 ((w_arith.Pri_100.eval_append_rename_right s) a) ((w_arith.Pri_100.eval_append_rename_right s) a * s.lam) y (fun p => (𝒮 p).T.q j) (exists_uniform_adjoint_residual_bound (exists_geometric_bound_of_generators (s.hom_100 n C₀ (ex n (j + 1) + 1)) l))
variable {n C₀}
def _root_.w_arith.Pri_100.siegel_family_estimate {s : Sc} (𝒮 : w_arith.Pri_100.Inv_100 A n C₀ s) (x : ∀ p : TupleClosureAxioms C₀ s.J, (characteristic_locus → ZMod ((p.1 : ℕ) ^ n)) → (𝒮 p).W.M.F)
    (z ε D : ℝ) : Prop :=
  ∀ L, locus_weight_bound s.J z L → ∃ y, IsRat d y ((w_arith.Pri_100.hom_200 s) + 1) D ∧ w_arith.Pri_100.CompatibleReductionLift 𝒮 ε ε y x L
def _root_.w_arith.Pri_100.finsum_over_fiber_eq_base_add_ite (s : Sc) : ℝ := (1 + 3 / √(w_arith.Pri_100.hom_200 s)) * lo (w_arith.Pri_100.weight_pairing_of_twisted_conjugacy s) s.lam * det_scaled_evaluations_eq_smul (w_arith.Pri_100.weight_pairing_of_twisted_conjugacy s)
variable (n C₀)
def _root_.w_arith.Pri_100.modular_measure_estimate (C₁ : ℝ) (j a c : ℕ) : Prop := ∀ᶠ s : Sc in w_arith.Pri_100.valuation_bound_of_canonical_data, ∀ (𝒮 : w_arith.Pri_100.Inv_100 A n C₀ s) (z : ℝ), 10 * s.FinitePlacePairing n C₀ ≤ z →
  z ≤ C₁ * s.J → w_arith.Pri_100.siegel_family_estimate d 𝒮 (fun p => (𝒮 p).T.G j) z ((w_arith.Pri_100.eval_append_rename_right s) a) ((w_arith.Pri_100.finsum_over_fiber_eq_base_add_ite s) * j * z + s.lam ^ c)
end Ari_102.PrimeLocalAnalysis
