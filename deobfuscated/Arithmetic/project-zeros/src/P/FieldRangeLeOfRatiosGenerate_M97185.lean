module
public import P.DistLeOfRareResidueError_M97387
public import P.MapProductLeDegreeFiltration_M98476
public import P.ScaledFiltrationEquivariantLe_M14477

@[expose] public section

noncomputable section
open MeasureTheory
open scoped NNReal BigOperators NumberField
namespace ExtendedRiemannHypothesis_1.GaloisAction
open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone weighted_atlas_transform com_125 com_125.Field com_125.Field.Quantitative_1

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

structure ResidueMeasureParameters (w : FlatUltrafilterModel L) (sc : RationalUltrascale) (g : FiniteSetWithZeroAndFinset) (c : ℕ) (σ₀ : Type) [Fintype σ₀] [DecidableEq σ₀]
    (h_arg_11094 h_arg_10458 : Type) [Fintype h_arg_11094] [DecidableEq h_arg_11094] [Fintype h_arg_10458] [DecidableEq h_arg_10458] (N : ℕ) [NeZero N]
    (Alg_100 : σ₀ ⊕ Unit → ℕ) [∀ γ, NeZero (Alg_100 γ)] (C : Type) [Fintype C] [DecidableEq C] {cp : LocallyPermutationInducedMap w.toExt} {p : PadicComplexValuation L}
    (S : EquivariantResidueModel w.toMaskedCoefficientBounds cp p) where
  integer_index_set : NumberFieldScaleData w sc g c σ₀ Unit h_arg_11094 h_arg_10458 N Alg_100
  log_terms_le_fractional_powers : w.ball_scale_condition c sc g
  quadratic_le_constant : 1000 ≤ c
  F : Finset (𝓞 L)
  cur : PairedUltrafilterData integer_index_set F
  lo : ℝ
  hi : ℝ
  lower_scale_ge : g.β ≤ lo
  lo_le : lo ≤ hi
  exp_factor_le_scale_sq : hi ≤ g.β * sc.T ^ 2
  exists_group_factorization : integer_index_set.NumberFieldApproximationData lo hi
  ratio : hi / lo ≤ Fintype.card C * (1 - 1 / sc.T)
  c₀ : C
  ul : C → 𝓞 L
  vanishes_at_base : ul c₀ = 0
  card_eq : Nat.card (𝓞 L ⧸ RingHom.ker p.1.ι) = Fintype.card C
  card_le : (Fintype.card C : ℝ) ≤ sc.T
  inj : Function.Injective fun v => p.1.ι (integer_index_set.τ • ul v)
  off : ∀ v v', integer_index_set.τ • ul v ≠ (cur.cN v' : 𝓞 L)
  norm_embedding_le_mul_height_of_ne_zero : ∀ v, NumberField.house (ul v : L) ≤ sc.T ^ 62
  ord : ∀ v q, S.res.valuation_neighborhood_condition cur.D.exi_107 ((p.1.ι (integer_index_set.τ • ul v) : prime_field_alg_closure p.1.P) : OnePoint (prime_field_alg_closure p.1.P)) q ≤
    g.β ^ 2 * sc.T ^ 40

namespace ResidueMeasureParameters

variable {w : FlatUltrafilterModel L} {sc : RationalUltrascale} {g : FiniteSetWithZeroAndFinset} {c : ℕ} {σ₀ : Type} [Fintype σ₀] [DecidableEq σ₀]
  {h_arg_11094 h_arg_10458 : Type} [Fintype h_arg_11094] [DecidableEq h_arg_11094] [Fintype h_arg_10458] [DecidableEq h_arg_10458] {N : ℕ} [NeZero N]
  {Alg_100 : σ₀ ⊕ Unit → ℕ} [∀ γ, NeZero (Alg_100 γ)] {C : Type} [Fintype C] [DecidableEq C] {cp : LocallyPermutationInducedMap w.toExt} {p : PadicComplexValuation L}
  {S : EquivariantResidueModel w.toMaskedCoefficientBounds cp p} (D : ResidueMeasureParameters w sc g c σ₀ h_arg_11094 h_arg_10458 N Alg_100 C S)

variable {w : FlatUltrafilterModel L} {sc : RationalUltrascale} {g : FiniteSetWithZeroAndFinset} {c : ℕ} {σ₀ : Type} [Fintype σ₀] [DecidableEq σ₀]
  {h_arg_11094 h_arg_10458 : Type} [Fintype h_arg_11094] [DecidableEq h_arg_11094] [Fintype h_arg_10458] [DecidableEq h_arg_10458] {N : ℕ} [NeZero N]
  {Alg_100 : σ₀ ⊕ Unit → ℕ} [∀ γ, NeZero (Alg_100 γ)] {C : Type} [Fintype C] [DecidableEq C] {cp : LocallyPermutationInducedMap w.toExt} {p : PadicComplexValuation L}
  {S : EquivariantResidueModel w.toMaskedCoefficientBounds cp p} (D : ResidueMeasureParameters w sc g c σ₀ h_arg_11094 h_arg_10458 N Alg_100 C S)

abbrev Y : characteristic_locus → mem_of_coordinate_extension w.D (Alg_100 (.inr ())) := D.integer_index_set.U (.inr ())

def coordinate_derivation : TranscendentalParameter (residue_backward_orbit p.1.P) S.R := S.res.scaled_filtration_equivariant_le D.cur.D.exi_107 D.cur.k D.integer_index_set.fin_100.toNNReal

def field_range_le_of_ratios_generate (v : C) : OnePoint (prime_field_alg_closure p.1.P) := ((p.1.ι (D.integer_index_set.τ • D.ul v) : prime_field_alg_closure p.1.P) : OnePoint (prime_field_alg_closure p.1.P))

def complex_vector_action (v : C) : characteristic_locus → mem_of_coordinate_extension w.D N := w.galois_translate 1 D.integer_index_set.X fun o => D.ul v * w.conjugate_integer_family 1 D.Y o

def measure_normalization_constant : ℝ := ∑ τ', weight_family_integral sc.n (D.integer_index_set.a (some (.inr ()), τ'))

def measure_constant_1 : ℝ := ∑ τ', weight_family_integral sc.n (D.integer_index_set.a (none, τ'))

def mem_span_variables_of_constant_coeff_zero : ℝ := D.measure_constant_1 + ∑ γ : σ₀, ∑ τ', weight_family_integral sc.n (D.integer_index_set.a (some (.inl γ), τ'))

def o (h_arg_13812 : ResidueMeasureParameters w sc g c σ₀ h_arg_11094 h_arg_10458 N Alg_100 C S) : ℝ := 20 * g.β * sc.T ^ (-20 : ℤ)

def residue_measure_scale (h_arg_13812 : ResidueMeasureParameters w sc g c σ₀ h_arg_11094 h_arg_10458 N Alg_100 C S) : ℝ := 4 * sc.T ^ (-9 : ℤ)

variable {D}

abbrev ControlledFiberMap {Γ : Type} (h_arg_13812 : ResidueMeasureParameters w sc g c σ₀ h_arg_11094 h_arg_10458 N Alg_100 C S) (Z : characteristic_locus → Γ) : S.R.F := S.ControlledFiberMap Z

variable (D)

theorem frobenius_scaling_of_admissible : D.coordinate_derivation.transcendental_parameter_condition :=
  S.res.scaled_filtration_parameter D.cur.D.exi_107 D.cur.k D.integer_index_set.fin_100.toNNReal

end ResidueMeasureParameters

end ExtendedRiemannHypothesis_1.GaloisAction
