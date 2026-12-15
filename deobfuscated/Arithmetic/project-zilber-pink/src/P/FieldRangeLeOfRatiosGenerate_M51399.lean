module
public import P.MapProductLeDegreeFiltration_M98476
public import P.ScaledFiltrationEquivariantLe_M14477
public import P.BoundedFiltrationResidueDistance_M47964
public import P.CoordinateDerivationBound_M16698
public import P.ScaledDepthWeightLowerBound_M10449
public import P.ScalePowLeCurrentIndex_M31899
public import P.ResidueBilinearLowerBound_M41629
public import P.IntegerShiftEstimate_M17192

namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

noncomputable section

open MeasureTheory
open scoped NNReal BigOperators NumberField

namespace com_125.Field.Quantitative_1.subspace_bound_condition

open Ari_102 Ari_102.PrimeLocalAnalysis MetricCone weighted_atlas_transform com_125.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]


structure ResidueMeasureParameters (w : FlatUltrafilterModel L) (sc : RationalUltrascale) (g : FiniteSetWithZeroAndFinset) (c : ℕ) (σ₀ : Type) [Fintype σ₀] [DecidableEq σ₀]
    (h_arg_11094 h_arg_10458 : Type) [Fintype h_arg_11094] [DecidableEq h_arg_11094] [Fintype h_arg_10458] [DecidableEq h_arg_10458] (N : ℕ) [NeZero N]
    (Alg_100 : σ₀ ⊕ Unit → ℕ) [∀ γ, NeZero (Alg_100 γ)] (C : Type) [Fintype C] [DecidableEq C] (p : PadicComplexValuation L) where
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
  ord : ∀ v q, (w.res p).valuation_neighborhood_condition cur.D.exi_107 ((p.1.ι (integer_index_set.τ • ul v) : prime_field_alg_closure p.1.P) : OnePoint (prime_field_alg_closure p.1.P)) q ≤
    g.β ^ 2 * sc.T ^ 40

namespace ResidueMeasureParameters

variable {w : FlatUltrafilterModel L} {sc : RationalUltrascale} {g : FiniteSetWithZeroAndFinset} {c : ℕ} {σ₀ : Type} [Fintype σ₀] [DecidableEq σ₀]
  {h_arg_11094 h_arg_10458 : Type} [Fintype h_arg_11094] [DecidableEq h_arg_11094] [Fintype h_arg_10458] [DecidableEq h_arg_10458] {N : ℕ} [NeZero N]
  {Alg_100 : σ₀ ⊕ Unit → ℕ} [∀ γ, NeZero (Alg_100 γ)] {C : Type} [Fintype C] [DecidableEq C] {p : PadicComplexValuation L}
  (D : ResidueMeasureParameters w sc g c σ₀ h_arg_11094 h_arg_10458 N Alg_100 C p)

abbrev Y : characteristic_locus → mem_of_coordinate_extension w.D (Alg_100 (.inr ())) := D.integer_index_set.U (.inr ())

def coordinate_derivation : TranscendentalParameter (residue_backward_orbit p.1.P) (w.A.res p.1.P).M := (w.res p).scaled_filtration_equivariant_le D.cur.D.exi_107 D.cur.k D.integer_index_set.fin_100.toNNReal

def field_range_le_of_ratios_generate (v : C) : OnePoint (prime_field_alg_closure p.1.P) := ((p.1.ι (D.integer_index_set.τ • D.ul v) : prime_field_alg_closure p.1.P) : OnePoint (prime_field_alg_closure p.1.P))

def complex_vector_action (v : C) : characteristic_locus → mem_of_coordinate_extension w.D N := w.galois_translate 1 D.integer_index_set.X fun o => D.ul v * w.conjugate_integer_family 1 D.Y o

def measure_normalization_constant : ℝ := ∑ τ', weight_family_integral sc.n (D.integer_index_set.a (some (.inr ()), τ'))

def measure_constant_1 : ℝ := ∑ τ', weight_family_integral sc.n (D.integer_index_set.a (none, τ'))

def mem_span_variables_of_constant_coeff_zero : ℝ := D.measure_constant_1 + ∑ γ : σ₀, ∑ τ', weight_family_integral sc.n (D.integer_index_set.a (some (.inl γ), τ'))

def o (h_arg_13812 : ResidueMeasureParameters w sc g c σ₀ h_arg_11094 h_arg_10458 N Alg_100 C p) : ℝ := 20 * g.β * sc.T ^ (-20 : ℤ)

def residue_measure_scale (h_arg_13812 : ResidueMeasureParameters w sc g c σ₀ h_arg_11094 h_arg_10458 N Alg_100 C p) : ℝ := 4 * sc.T ^ (-9 : ℤ)

def integer_ring_measure_data : IntegerRingMeasures.Data_1 w sc g c σ₀ h_arg_11094 h_arg_10458 N Alg_100 C p := { D with }

variable {D}

abbrev ControlledFiberMap {Γ : Type} (D : ResidueMeasureParameters w sc g c σ₀ h_arg_11094 h_arg_10458 N Alg_100 C p) (Z : characteristic_locus → Γ) : (w.A.res p.1.P).M.F :=
  witt_lift_matrix_condition (w.A.res p.1.P) Z

variable (D)

theorem frobenius_scaling_of_admissible : D.coordinate_derivation.transcendental_parameter_condition :=
  (w.res p).scaled_filtration_parameter D.cur.D.exi_107 D.cur.k D.integer_index_set.fin_100.toNNReal

theorem coordinate_derivation_bound_2 (t : ℝ≥0) (mem_base_of_mem_dvr_localizations : 1 ≤ t) (ht : D.hi ≤ t) (ht' : (t : ℝ) ≤ g.β * sc.T ^ 2) :
    t * D.measure_normalization_constant - D.o ≤ TranscendentalParameter.estimate_of_single_depth_weight OnePoint.infty (t • D.ControlledFiberMap D.Y) D.coordinate_derivation - D.coordinate_derivation.coefficient_bound_of_algebraic_independence :=
  D.integer_ring_measure_data.coordinate_derivation_bound_2 t mem_base_of_mem_dvr_localizations ht ht'

theorem controlled_fiber_estimate (v : C) (t : ℝ≥0) (ht : (t : ℝ) ≤ D.lo) :
    t * D.mem_span_variables_of_constant_coeff_zero - D.o ≤ TranscendentalParameter.estimate_of_single_depth_weight (D.field_range_le_of_ratios_generate v) (t • D.ControlledFiberMap fun o => (D.complex_vector_action v o, D.integer_index_set.T₀ o)) D.coordinate_derivation :=
  D.integer_ring_measure_data.controlled_fiber_estimate v t ht

theorem scaled_depth_weight_lower_bound (t : ℝ≥0) (ht : (t : ℝ) ≤ D.lo) :
    t * D.measure_constant_1 - D.o ≤ TranscendentalParameter.estimate_of_single_depth_weight ((0 : prime_field_alg_closure p.1.P) : OnePoint (prime_field_alg_closure p.1.P)) (t • D.ControlledFiberMap D.integer_index_set.X) D.coordinate_derivation :=
  D.integer_ring_measure_data.scaled_depth_weight_lower_bound t ht

theorem fiber_map_derivation_error (t : ℝ≥0) (mem_base_of_mem_dvr_localizations : 1 ≤ t) (ht : D.hi ≤ t) (ht' : (t : ℝ) ≤ g.β * sc.T ^ 2) :
    -D.o ≤ TranscendentalParameter.estimate_of_single_depth_weight ((0 : prime_field_alg_closure p.1.P) : OnePoint (prime_field_alg_closure p.1.P)) (t • D.ControlledFiberMap D.integer_index_set.X) D.coordinate_derivation - D.coordinate_derivation.coefficient_bound_of_algebraic_independence :=
  D.integer_ring_measure_data.fiber_map_derivation_error t mem_base_of_mem_dvr_localizations ht ht'

theorem integral_coordinate_compatibility (u : 𝓞 L) (hu : ∀ v', D.integer_index_set.τ • u ≠ (D.cur.cN v' : 𝓞 L))
    (hh : Real.log (1 + NumberField.house (u : L)) ≤ sc.T ^ 2) (v : C)
    (huv : p.1.ι (D.integer_index_set.τ • u) = p.1.ι (D.integer_index_set.τ • D.ul v)) (V₀ : characteristic_locus → 𝓞 L) (h_ne_zero_1096 : Loc V₀)
    (hpr : thi_100 (fun o => V₀ o ≠ D.integer_index_set.V none o + u * D.integer_index_set.V (some (.inr ())) o) ≤ sc.τ / 4) (x : w.W.M.F)
    (hx : w.galois_approximation_condition sc D.integer_index_set.a (fun α => α.elim V₀ fun γ => w.conjugate_integer_family 1 (D.integer_index_set.U γ)) x) :
    dist (D.coordinate_derivation.exi_113 (D.field_range_le_of_ratios_generate v)) (w.map_105 p x) ≤ D.residue_measure_scale :=
  D.integer_ring_measure_data.integral_coordinate_compatibility u hu hh v huv V₀ h_ne_zero_1096 hpr x hx

theorem integral_coordinate_estimate_2 (u : 𝓞 L) (hu : ∀ v', D.integer_index_set.τ • u ≠ (D.cur.cN v' : 𝓞 L))
    (hh : Real.log (1 + NumberField.house (u : L)) ≤ sc.T ^ 2) (v : C)
    (huv : p.1.ι (D.integer_index_set.τ • u) = p.1.ι (D.integer_index_set.τ • D.ul v)) (V₀ : characteristic_locus → 𝓞 L) (h_ne_zero_1096 : Loc V₀)
    (hpr : thi_100 (fun o => V₀ o ≠ D.integer_index_set.V none o + u * D.integer_index_set.V (some (.inr ())) o) ≤ sc.τ / 4) (x : w.W.M.F)
    (hx : w.galois_approximation_condition sc D.integer_index_set.a (fun α => α.elim V₀ fun γ => w.conjugate_integer_family 1 (D.integer_index_set.U γ)) x)
    (t : ℝ≥0) (ht : (t : ℝ) ≤ D.integer_index_set.fin_100) :
    t * isi_100 (w.map_105 p x) ^ 2 - t * (isi_100 (w.map_105 p x) + 1) * sc.T ^ (-8 : ℤ) ≤ TranscendentalParameter.estimate_of_single_depth_weight (D.field_range_le_of_ratios_generate v) (t • w.map_105 p x) D.coordinate_derivation :=
  D.integer_ring_measure_data.integral_coordinate_estimate_2 u hu hh v huv V₀ h_ne_zero_1096 hpr x hx t ht

theorem residue_bilinear_lower_bound (B : FilteredNilpotentGenerators) (hB : B.Is fun o => (D.integer_index_set.X o, D.integer_index_set.T₀ o, D.Y o)) :
    -(D.mem_span_variables_of_constant_coeff_zero + D.measure_normalization_constant) - D.o / (g.β * sc.T ^ 2) ≤
      matrix_family_bilinear_form D.coordinate_derivation (TranscendentalParameter.algebraic_relation_of_cofinite_specializations (residue_backward_orbit p.1.P) (w.map_105 p (B.exi_106 w.W))) :=
  D.integer_ring_measure_data.residue_bilinear_lower_bound B hB

theorem index_le_of_coeff_not_dvd : D.coordinate_derivation.coefficient_bound_of_algebraic_independence ≤ (D.cur.k * D.integer_index_set.D₁ + D.cur.err) / (D.cur.k * D.integer_index_set.fin_100) := by
  have hA : 0 ≤ D.integer_index_set.fin_100 := le_trans g.beta_condition.le D.integer_index_set.beta_le_mul
  have h1 := (w.res p).equivariant_coefficient_bound D.cur.D.exi_107 D.cur.k D.integer_index_set.fin_100.toNNReal
  rw [Real.coe_toNNReal _ hA] at h1
  exact h1.trans (div_le_div_of_nonneg_right D.cur.index_le_of_coeff_not_dvd (by positivity))

theorem integer_shift_estimate (u : 𝓞 L) (hu : ∀ v', D.integer_index_set.τ • u ≠ (D.cur.cN v' : 𝓞 L))
    (hh : Real.log (1 + NumberField.house (u : L)) ≤ sc.T ^ 2) (V₀ : characteristic_locus → 𝓞 L) (h_ne_zero_1096 : Loc V₀)
    (hpr : thi_100 (fun o => V₀ o ≠ D.integer_index_set.V none o + u * D.integer_index_set.V (some (.inr ())) o) ≤ sc.τ / 4) (x : w.W.M.F)
    (hx : w.galois_approximation_condition sc D.integer_index_set.a (fun α => α.elim V₀ fun γ => w.conjugate_integer_family 1 (D.integer_index_set.U γ)) x) :
    isi_100 D.coordinate_derivation ^ 2 ≤ isi_100 (w.map_105 p x) ^ 2 + (isi_100 (w.map_105 p x) + 1) * sc.T ^ (-8 : ℤ) :=
  D.integer_ring_measure_data.integer_shift_estimate u hu hh V₀ h_ne_zero_1096 hpr x hx

theorem residue_square_estimate (x : w.W.M.F)
    (hx : w.galois_approximation_condition sc (D.integer_index_set.a ∘ @Equiv.swap _ (Classical.decEq _) (none, D.integer_index_set.τ) (some (.inr ()), D.integer_index_set.τ)) D.integer_index_set.V x) :
    isi_100 D.coordinate_derivation ^ 2 ≤ isi_100 (w.map_105 p x) ^ 2 + (isi_100 (w.map_105 p x) + 1) * sc.T ^ (-8 : ℤ) :=
  D.integer_ring_measure_data.residue_square_estimate x hx

end ResidueMeasureParameters

end com_125.Field.Quantitative_1.subspace_bound_condition
