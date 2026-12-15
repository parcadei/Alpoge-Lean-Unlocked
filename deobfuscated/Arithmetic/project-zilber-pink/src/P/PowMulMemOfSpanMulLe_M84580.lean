module

public import P.ScaledFiltrationEquivariantLe_M07581
import P.ExistsColumnChoiceForDetProduct_M79394

@[expose] public section

open Filter Topology Asymptotics MeasureTheory
open scoped NNReal BigOperators

namespace Ari_102.number_field_zeta_condition

open UltrafilterScale FiniteCountingMeasure_1

private theorem epsilon_nonneg_1 (n r : ℕ) : 0 ≤ exi_112 n r := by
  unfold exi_112
  exact Real.sqrt_nonneg _

private theorem scaled_parameter_square (n : ℕ) {r : ℕ} (hr : 0 < r) : (exi_112 n r * r) ^ 2 = 32 * n * r + 64 * n ^
    2 := by
  have hr' : (r : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hr.ne'
  rw [mul_pow, exi_112, Real.sq_sqrt (by positivity)]
  field_simp

private theorem left_identity_le_prime_scale (n r : ℕ) : exi_112 n r ≤ prime_scale_factor n r := by
  unfold prime_scale_factor
  have he := epsilon_nonneg_1 n r
  have h2 : 2 * exi_112 n r ≤ √(8 * exi_112 n r + 4 * exi_112 n r ^ 2) := by
    calc 2 * exi_112 n r = √((2 * exi_112 n r) ^ 2) := (Real.sqrt_sq (by linarith)).symm
      _ ≤ _ := Real.sqrt_le_sqrt (by nlinarith)
  linarith [Real.sqrt_nonneg (8 * exi_112 n r + 4 * exi_112 n r ^ 2)]

private theorem le_of_sq_le_sq_nonneg_1 {a b : ℝ} (hb : 0 ≤ b) (h : a ^ 2 ≤ b ^ 2) : a ≤ b :=
  (le_abs_self a).trans ((Real.sqrt_sq_eq_abs a).symm.le.trans
    ((Real.sqrt_le_sqrt h).trans (Real.sqrt_sq hb).le))

private theorem eventually_one_le_scale (R : UltrafilterScale) : ∀ᶠ i in (R.U : Filter ℕ), 1 ≤ R.J i :=
  R.hU (R.blo_104.eventually_ge_atTop 1)

namespace EquivariantCone
variable {R : UltrafilterScale} (W : EquivariantCone R)

private theorem cardinality_bound_nonneg : 0 ≤ W.determinant_product_equations_of_fintype :=
  mul_nonneg (Nat.cast_nonneg _) W.quadratic_bound.le

theorem valuation_sequence_parameter_comparison {𝔭 : PadicComplexValuation} (h_prime_4 : 𝔭.AffineRelationSystem R) {𝔖} (hc : W.valuation_sequence_condition_1 𝔭 𝔖) {r z} (hl : W.admissible_sequence_family 𝔭 𝔖 r
    z) {X L Y V : prime_residue_family}
    {prime_parameter_2 residue_subspace_element} (hX : R.locus_weight_bound X prime_parameter_2) (hL : R.locus_weight_bound L residue_subspace_element) (hX' : prime_parameter_2 ∈ 𝔖) (hL' : residue_subspace_element ∈ 𝔖) (hY : ∀ i,
             Loc (Y i))
    {β : prime_measure_index_1} (hβ : R.finite_family_count_condition β) (h_ne_zero_1056 : ∀ᶠ i in (R.U : Filter ℕ), β i ≠ 0)
    (h_loc_16413 : R.residue_family_compatible L (β • X + (𝔭.encard_ge_of_short_vector ^ r) • Y)) (hb : R.rooted_direction_relation Y fun i => Real.exp (z r i) / R.J i)
    (h_loc_15676 : ∀ᶠ i in (R.U : Filter ℕ), R.J i * |β i| * Real.exp (prime_parameter_2 i) ≤ Real.exp (z 0 i))
    (hV : R.locus_weight_bound V (z 0)) (hi : ∀ i, ProbabilityTheory.IndepFun (V i) (fun ω => (X i ω, L i ω, Y
        i ω)) IntegralFieldRealization) :
    dist (W.ν 𝔭 (W.ζ r X)) (W.ν 𝔭 (W.ζ r L)) ^ 2 ≤
      (32 * R.n * r + 64 * R.n ^ 2) * W.determinant_product_equations_of_fintype + 8 * r * W.smooth_transition_chain_rule 𝔭 (W.ζ 1 V) (W.ζ r (V + β • X)) := by
  have hd : ResidueScaleEstimates R 𝔭 r z X L Y prime_parameter_2 residue_subspace_element β := ⟨hX, hL, hY, hβ, h_ne_zero_1056, h_loc_16413, hb, h_loc_15676⟩
  have hψ : Measurable fun t : ℤ × ℤ × ℤ => ![t.1, t.2.1, t.2.2] := measurable_of_countable _
  have hiV : R.joint_vs_product_residue_error V ![X, L, Y] := by
    refine residue_family_of_realization (hV.1 ()) hd.exists_column_choice_for_det_product fun i => ?_
    have e : (fun ω α => ![X, L, Y] α i ω) =
        (fun t : ℤ × ℤ × ℤ => ![t.1, t.2.1, t.2.2]) ∘ fun ω => (X i ω, L i ω, Y i ω) := by
      funext ω α
      fin_cases α <;> rfl
    rw [e]
    exact (hi i).comp measurable_id hψ
  have hs := (hd.residue_condition_add_smul hV hiV).1
  have h_mem_256 : R.prime_residue_bounds ![V, X] ![z 0, prime_parameter_2] := prime_residue_bounds_translate hV hd.exists_column_choice_for_det_product hiV 0 hX
  have key := fun V' (h1 : R.locus_weight_bound V' (z 0)) (h2 : R.joint_vs_product_residue_error V' ![X, L, Y]) => by
    have hst := hd.con_101 W h_prime_4 hc hl h1 h2
    rwa [transition_shifted_residue_eq W h_prime_4 h_mem_256 (prime_residue_bounds_translate h1 hd.exists_column_choice_for_det_product h2 0 hX) hs] at hst
  have hnn := (sq_nonneg _).trans (key V hV hiV)
  have hle := valuation_locus_measure_estimate W h_prime_4 hc hX hL hX' hL' hY (hl.1 0 (Nat.zero_le _)).2 (hl.1 0
      (Nat.zero_le _)).1
    (r : ℝ≥0) fun V' h1 h2 => (le_abs_self _).trans (Real.abs_le_sqrt (key V' h1 h2))
  rw [sq]
  exact (mul_le_mul hle hle dist_nonneg (Real.sqrt_nonneg _)).trans (Real.mul_self_sqrt hnn).le

def Tow_100 (R : UltrafilterScale) (𝔖 : Set (ℕ → ℝ)) (z : ℕ → ℝ) : Prop :=
  ∀ k : ℕ, (fun i => z i + k * Real.log (2 * R.J i ^ 2 * R.P₀ i)) ∈ 𝔖

private theorem Tow_100.pow_mul_mem_of_span_mul_le {𝔖} {z : ℕ → ℝ} (h : Tow_100 R 𝔖 z) : z ∈ 𝔖 := by
  simpa using h 0

private theorem exponential_measure_bound (z : ℕ → ℝ) (k : ℕ) : ∀ᶠ i in (R.U : Filter ℕ),
    Real.exp (z i + ((k + 1 : ℕ) : ℝ) * scaled_filtration_equivariant_le R i) =
      Real.exp (z i + (k : ℝ) * scaled_filtration_equivariant_le R i) * (2 * R.J i ^ 2 * R.P₀ i) := by
  filter_upwards [eventually_one_le_scale R] with i hi
  rw [Nat.cast_succ, add_mul, one_mul, ← add_assoc, Real.exp_add, exp_scaled_bound_eq_product hi]

private theorem scaled_sequence_family {𝔖} {P : ℕ → ℕ} (hP : ∀ᶠ i in (R.U : Filter ℕ), P i ∈ R.exists_group_factorization i) (hg
    : W.Num_100 𝔖 P)
    {z} (hz : Tow_100 R 𝔖 z) (hs : R.max_valuation_eq_pow_mul_max_valuation z) (r : ℕ) :
    W.admissible_sequence_family (.fin P) 𝔖 r fun α i => z i + (r + 1 - α : ℕ) * scaled_filtration_equivariant_le R i := by
  refine ⟨fun α _ => ⟨hz (r + 1 - α), valuation_coordinate_add_scaled hs _⟩, fun α hα => ⟨?_, ?_⟩⟩
  · refine hg.2.2 _ (hz (r + 1 - α)) _ (hz (r + 1 - (α + 1))) ?_
    filter_upwards [exponential_measure_bound z (r + 1 - (α + 1))] with i hi
    rw [show r + 1 - α = r + 1 - (α + 1) + 1 by omega, hi]
    exact le_of_eq (mul_comm _ _)
  · filter_upwards [exponential_measure_bound z (r + 1 - (α + 1)), eventually_one_le_scale R, hP] with i hi blo_104 hPi
    rw [show r + 1 - α = r + 1 - (α + 1) + 1 by omega, hi]
    have h_loc_2631 := Finset.mem_Icc.1 (Finset.mem_filter.1 hPi).1
    have hle : (P i : ℝ) ≤ 2 * R.J i ^ 10 :=
      (Nat.cast_le.2 h_loc_2631.2).trans (Nat.floor_le (by positivity))
    have hP0 : R.J i ^ 10 ≤ (R.P₀ i : ℝ) := Nat.le_ceil _
    have h_loc_18133 : (P i : ℝ) ≤ 2 * R.P₀ i := by linarith
    have hJP : R.J i * (P i : ℝ) ≤ 2 * R.J i ^ 2 * R.P₀ i := by
      have h0 : (0 : ℝ) ≤ 2 * R.J i * R.P₀ i := by positivity
      nlinarith [mul_le_mul_of_nonneg_left h_loc_18133 (by linarith : (0 : ℝ) ≤ R.J i),
        mul_le_mul_of_nonneg_right blo_104 h0]
    have hE := Real.exp_pos (z i + ((r + 1 - (α + 1) : ℕ) : ℝ) * scaled_filtration_equivariant_le R i)
    simp only [PadicComplexValuation.encard_ge_of_short_vector, Int.cast_natCast]
    nlinarith

private theorem eventually_exp_shift_bound (z : ℕ → ℝ) {k : ℕ} (hk : 1 ≤ k) :
    ∀ᶠ i in (R.U : Filter ℕ), 2 * R.J i * Real.exp (z i) ≤ Real.exp (z i + k * scaled_filtration_equivariant_le R i) := by
  filter_upwards [eventually_one_le_scale R] with i hi
  have h1 := one_le_scaled_block_weight hi
  have hP : (1 : ℝ) ≤ R.P₀ i := one_le_base_scale_of_one_le_major_scale hi
  have hk' : Real.exp (scaled_filtration_equivariant_le R i) ≤ Real.exp (k * scaled_filtration_equivariant_le R i) :=
    Real.exp_le_exp.2 (le_mul_of_one_le_left (Real.log_nonneg h1) (by exact_mod_cast hk))
  rw [exp_scaled_bound_eq_product hi] at hk'
  have h2 : 2 * R.J i ≤ 2 * R.J i ^ 2 * R.P₀ i := by nlinarith
  rw [Real.exp_add]
  have hE := Real.exp_pos (z i)
  nlinarith

theorem locus_weight_preorder_bound {𝔖} {P : ℕ → ℕ} (hP : ∀ᶠ i in (R.U : Filter ℕ), P i ∈ R.exists_group_factorization i) (hg :
    W.Num_100 𝔖 P) {z}
    (hz : Tow_100 R 𝔖 z) {X X₂ : prime_residue_family} (h : R.locus_weight_bound X z) (h₂ : R.locus_weight_bound X₂ z) {r : ℕ} (hr : 0 < r)
    (hc : R.SubmodulePreorder (fun i => P i ^ r) X X₂) :
    dist (W.ν (.fin P) (W.ζ r X)) (W.ν (.fin P) (W.ζ r X₂)) ≤ exi_112 R.n r * r * √W.determinant_product_equations_of_fintype := by
  have h_loc_2816 := affine_relations_of_eventual_factorization hP
  have hs : R.max_valuation_eq_pow_mul_max_valuation z := h.2.1 ()
  have prime_level : ∀ i, Loc (X i) := h.1 ()
  have h_loc_5788 : ∀ i, Loc (X₂ i) := h₂.1 ()
  have h_le_5400 : R.finite_family_count_condition (1 : prime_measure_index_1) := ⟨0, .of_forall fun i => by simp⟩
  have eva_108 : ∀ᶠ i in (R.U : Filter ℕ), (1 : prime_measure_index_1) i ≠ 0 := .of_forall fun i => one_ne_zero
  have h_loc_16413 : R.residue_family_compatible X₂ ((1 : prime_measure_index_1) • X + ((PadicComplexValuation.fin P).encard_ge_of_short_vector ^ r) • exists_factor_cyclic_quotient (fun i => P i ^ r) X X₂) := by
    convert residue_compatible_of_preorder hc using 2 <;> funext i ω <;> simp [PadicComplexValuation.encard_ge_of_short_vector]
  have hb : R.rooted_direction_relation (exists_factor_cyclic_quotient (fun i => P i ^ r) X X₂)
      fun i => Real.exp (z i + ((r + 1 - r : ℕ) : ℝ) * scaled_filtration_equivariant_le R i) / R.J i := by
    refine filtered_model_lift_of_exp_bound_1 _ h h₂ ?_
    filter_upwards [eventually_exp_shift_bound (R := R) z (k := r + 1 - r) (by omega), eventually_one_le_scale R] with i h1 h2
    rw [le_div_iff₀ (by linarith)]
    linarith
  have h_loc_15676 : ∀ᶠ i in (R.U : Filter ℕ),
      R.J i * |(1 : prime_measure_index_1) i| * Real.exp (z i) ≤ Real.exp (z i + ((r + 1 - 0 : ℕ) : ℝ) * scaled_filtration_equivariant_le R i)
          := by
    filter_upwards [eventually_exp_shift_bound (R := R) z (k := r + 1 - 0) (by omega), eventually_one_le_scale R] with i h1 h2
    simp only [Pi.one_apply, abs_one, Int.cast_one, mul_one]
    nlinarith [Real.exp_pos (z i)]
  have hd : ResidueScaleEstimates R (.fin P) r (fun α i => z i + ((r + 1 - α : ℕ) : ℝ) * scaled_filtration_equivariant_le R i) X X₂
      (exists_factor_cyclic_quotient (fun i => P i ^ r) X X₂) z z 1 := ⟨h, h₂, local_factor_quotient _ prime_level h_loc_5788, h_le_5400, eva_108, h_loc_16413, hb, h_loc_15676⟩
  have hpos : 0 ≤ exi_112 R.n r * r * √W.determinant_product_equations_of_fintype :=
    mul_nonneg (mul_nonneg (epsilon_nonneg_1 _ _) (Nat.cast_nonneg _)) (Real.sqrt_nonneg _)
  refine valuation_locus_measure_estimate W h_loc_2816 hg.1 h h₂ hz.pow_mul_mem_of_span_mul_le hz.pow_mul_mem_of_span_mul_le (local_factor_quotient (fun i => P i ^ r) prime_level h_loc_5788)
    (valuation_coordinate_add_scaled hs _) (hz (r + 1 - 0)) _ fun V hV hiV => le_of_sq_le_sq_nonneg_1 hpos ?_
  have h_mem_256 : R.prime_residue_bounds ![V, X] ![_, z] := prime_residue_bounds_translate hV hd.exists_column_choice_for_det_product hiV 0 h
  have hF := invariant_family_of_shear (Inv_100.invariant_siegel_family_of_specialization (prime_residue_bounds_swap h_mem_256)) h_le_5400 eva_108 (hd.residue_condition_add_smul hV hiV).1
  have e1 : V + (1 : prime_measure_index_1) • X = V + X := by
    funext i ω
    simp
  rw [e1] at hF
  have nonvanishing_on_closed_ball_of_frequently := hg.2.1 ![V, X] _ h_mem_256 (fun α => by fin_cases α; exacts [hz (r + 1 - 0), hz.pow_mul_mem_of_span_mul_le]) (by
    filter_upwards [h_loc_15676] with i hi
    simpa using hi)
  have hst := hd.con_101 W h_loc_2816 hg.1 (W.scaled_sequence_family hP hg hz hs r) hV hiV
  have hcd : W.smooth_transition_chain_rule (.fin P) (W.ζ 1 V) (W.ζ r (V + X)) = 0 := nonvanishing_on_closed_ball_of_frequently _ (invariant_family_action_mem_range W hF (r : ℝ≥0) 0) _ (invariant_family_action_mem_range
      W hF 1 1)
  rw [e1, hcd, mul_zero, add_zero] at hst
  rw [mul_pow, scaled_parameter_square R.n hr, Real.sq_sqrt W.cardinality_bound_nonneg]
  exact hst

private theorem prime_residue_bounds_compare {𝔖} {P : ℕ → ℕ} (hP : ∀ᶠ i in (R.U : Filter ℕ), P i ∈ R.exists_group_factorization
    i) (hg : W.Num_100 𝔖 P) {x y}
    (hx : Tow_100 R 𝔖 x) (hy : Tow_100 R 𝔖 y) {X X' Y : prime_residue_family} (h : R.prime_residue_bounds ![X, Y] ![x, y])
    (h' : R.prime_residue_bounds ![X', Y] ![x, y]) {r : ℕ} (hr : 0 < r) (hc : R.SubmodulePreorder (fun i => P i ^ r) X X') :
    dist (W.ν (.fin P) (W.ζ r X ⊞ W.ζ r Y)) (W.ν (.fin P) (W.ζ r X' ⊞ W.ζ r Y)) ≤
      √(8 * exi_112 R.n r + 4 * exi_112 R.n r ^ 2) * r * √W.determinant_product_equations_of_fintype := by
  have h_loc_2816 := affine_relations_of_eventual_factorization hP
  have hF : Inv_100 R ![X, Y] := Inv_100.invariant_siegel_family_of_specialization h
  have hF' : Inv_100 R ![X', Y] := Inv_100.invariant_siegel_family_of_specialization h'
  have hδ := W.locus_weight_preorder_bound hP hg hx (X := X) (X₂ := X') (h.specialization_add_smul 0) (h'.specialization_add_smul 0) hr hc
  have hip : matrix_family_bilinear_form (W.ζ r X) (W.ζ r Y) ≤ matrix_family_bilinear_form (W.ζ r X') (W.ζ r Y) :=
    ((pairing_scaled_generators_zero W hF (α := 0) (γ := 1) (by decide) _ _).trans (pairing_scaled_generators_zero W hF' (α := 0) (γ := 1) (by decide)
        _ _).symm).le
  have hsq := valuation_square_error_bound W h_loc_2816 hip hδ
  have nonvanishing_on_closed_ball_of_frequently := hg.1 ![X, Y] ![x, y] h (fun α => by fin_cases α; exacts [hx.pow_mul_mem_of_span_mul_le, hy.pow_mul_mem_of_span_mul_le])
  have hcd : W.smooth_transition_chain_rule (.fin P) (W.ζ r Y) (W.ζ r X) = 0 := nonvanishing_on_closed_ball_of_frequently _ (invariant_family_action_mem_range W hF (r : ℝ≥0) 0) _ (invariant_family_action_mem_range W hF
      (r : ℝ≥0) 1)
  rw [hcd, W.zeta_size_eq_mul_sqrt (X := Y) (z := y) (h.specialization_add_smul 1), mul_zero, add_zero, NNReal.coe_natCast] at hsq
  have he := epsilon_nonneg_1 R.n r
  have h_loc_9582 : 0 ≤ 8 * exi_112 R.n r + 4 * exi_112 R.n r ^ 2 := by nlinarith
  refine le_of_sq_le_sq_nonneg_1 (by positivity) (hsq.trans (le_of_eq ?_))
  linear_combination (-((r : ℝ) ^ 2 * √W.determinant_product_equations_of_fintype ^ 2)) * Real.sq_sqrt h_loc_9582

private theorem binary_residue_comparison {𝔖} {P : ℕ → ℕ} (hP : ∀ᶠ i in (R.U : Filter ℕ), P i ∈ R.exists_group_factorization
    i) (hg : W.Num_100 𝔖 P) {x y}
    (hx : Tow_100 R 𝔖 x) (hy : Tow_100 R 𝔖 y) {X Y X₂ Y₂ : prime_residue_family} (h : R.prime_residue_bounds ![X, Y] ![x, y])
    (h₂ : R.prime_residue_bounds ![X₂, Y₂] ![x, y]) {r : ℕ} (hr : 0 < r) (hX : R.SubmodulePreorder (fun i => P i ^ r) X X₂)
    (hY : R.SubmodulePreorder (fun i => P i ^ r) Y Y₂) :
    dist (W.ν (.fin P) (W.ζ r X ⊞ W.ζ r Y)) (W.ν (.fin P) (W.ζ r X₂ ⊞ W.ζ r Y₂)) ≤ prime_scale_factor R.n r * r *
        √W.determinant_product_equations_of_fintype := by
  obtain ⟨X₃, h13, h23, h_le_644, h_arg_7203⟩ :=
    exists_residue_bound_extension h h₂ (fun i => P i ^ r) (eventually_prime_pow_le_exp hP (h.2.1 0) r) hX
  have s1 := W.prime_residue_bounds_compare hP hg hx hy h h13 hr h_le_644
  have s2 := W.prime_residue_bounds_compare hP hg hy hx (prime_residue_bounds_swap h13) (prime_residue_bounds_swap h23) hr hY
  rw [MetricConeWithPairing.binary_sum_comm (W.ζ r Y), MetricConeWithPairing.binary_sum_comm (W.ζ r Y₂)] at s2
  have mul_vec_eq_zero_of_det_ne_zero := W.prime_residue_bounds_compare hP hg hx hy h23 h₂ hr h_arg_7203
  refine (dist_triangle4 _ _ _ _).trans ((add_le_add (add_le_add s1 s2) mul_vec_eq_zero_of_det_ne_zero).trans (le_of_eq ?_))
  unfold prime_scale_factor
  ring

theorem prime_power_tower_estimate {𝔖} {P : ℕ → ℕ} (hP : ∀ᶠ i in (R.U : Filter ℕ), P i ∈ R.exists_group_factorization i) (hg :
    W.Num_100 𝔖 P) {σ : Type}
    [Fintype σ] (hσ : Fintype.card σ ≤ 2) {z : σ → ℕ → ℝ} (hz : ∀ α, Tow_100 R 𝔖 (z α) ∧ 0 < R.hom_100 (z
        α))
    {Z Z₂ : σ → prime_residue_family} (h : R.prime_residue_bounds Z z) (h₂ : R.prime_residue_bounds Z₂ z) {r : ℕ} (hr : 0 < r)
    (hc : ∀ α, R.SubmodulePreorder (fun i => P i ^ r) (Z α) (Z₂ α)) :
    dist (W.ν (.fin P) ((r : ℝ≥0) • W.K Z fun p => top R.n 1 p.2))
      (W.ν (.fin P) ((r : ℝ≥0) • W.K Z₂ fun p => top R.n 1 p.2)) ≤ prime_scale_factor R.n r * r * √W.determinant_product_equations_of_fintype := by
  have hpos : 0 ≤ prime_scale_factor R.n r * r * √W.determinant_product_equations_of_fintype := by
    unfold prime_scale_factor
    positivity
  rcases (by omega : Fintype.card σ = 0 ∨ Fintype.card σ = 1 ∨ Fintype.card σ = 2) with h0 | h1 | h2
  · have := Fintype.card_eq_zero_iff.1 h0
    rw [show Z₂ = Z from funext fun α => isEmptyElim α, dist_self]
    exact hpos
  · obtain ⟨α, hα⟩ := Fintype.card_eq_one_iff.1 h1
    let e : Unit ≃ σ := ⟨fun _ => α, fun _ => (), fun _ => rfl, fun y => (hα y).symm⟩
    have hK : ∀ Z' : σ → prime_residue_family, R.prime_residue_bounds Z' z →
        W.K Z' (fun p => top R.n 1 p.2) = W.ζ 1 (Z' α) := fun Z' hZ' =>
      (W.invariant_family_reindex (Inv_100.invariant_siegel_family_of_specialization hZ') e _).symm
    rw [hK Z h, hK Z₂ h₂, ← W.zeta_eq_smul_one (h.specialization_add_smul α), ← W.zeta_eq_smul_one (h₂.specialization_add_smul α)]
    refine (W.locus_weight_preorder_bound hP hg (hz α).1 (h.specialization_add_smul α) (h₂.specialization_add_smul α) hr (hc α)).trans ?_
    gcongr
    exact left_identity_le_prime_scale _ _
  · let e : Fin 2 ≃ σ := (Fintype.equivFinOfCardEq h2).symm
    have e1 : ∀ {T : Type} (f : σ → T), f ∘ e.toEmbedding = ![f (e 0), f (e 1)] := fun f => by
      funext k
      fin_cases k <;> rfl
    have nor_101 : ∀ Z' : σ → prime_residue_family, R.prime_residue_bounds Z' z → R.prime_residue_bounds ![Z' (e 0), Z' (e 1)] ![z (e 0), z (e 1)]
        := by
      intro Z' hZ'
      have := hZ'.comp e.toEmbedding
      rwa [e1 Z', e1 z] at this
    have hK : ∀ Z' : σ → prime_residue_family, R.prime_residue_bounds Z' z →
        W.K Z' (fun p => top R.n 1 p.2) = W.ζ 1 (Z' (e 0)) ⊞ W.ζ 1 (Z' (e 1)) := by
      intro Z' hZ'
      rw [← W.invariant_family_reindex (Inv_100.invariant_siegel_family_of_specialization hZ') e, ← pair_kernel_eq_sum W (Inv_100.invariant_siegel_family_of_specialization (nor_101 Z' hZ'))]
      congr 1
      funext k
      fin_cases k <;> rfl
    rw [hK Z h, hK Z₂ h₂, MetricConeWithPairing.smul_metric_cone_box, MetricConeWithPairing.smul_metric_cone_box, ← W.zeta_eq_smul_one (h.specialization_add_smul (e 0)),
      ← W.zeta_eq_smul_one (h.specialization_add_smul (e 1)), ← W.zeta_eq_smul_one (h₂.specialization_add_smul (e 0)), ← W.zeta_eq_smul_one (h₂.specialization_add_smul (e 1))]
    exact W.binary_residue_comparison hP hg (hz (e 0)).1 (hz (e 1)).1 (nor_101 Z h) (nor_101 Z₂ h₂) hr (hc (e
        0)) (hc (e 1))

end EquivariantCone

theorem prime_scale_tendsto_zero (n : ℕ) : Tendsto (prime_scale_factor n) atTop (𝓝 0) := by
  have h1 : Tendsto (fun r : ℕ => (8 * n : ℝ) / r) atTop (𝓝 0) :=
      tendsto_const_div_atTop_nhds_zero_nat _
  have h2 : Tendsto (fun r : ℕ => exi_112 n r) atTop (𝓝 0) := by
    have h3 := ((h1.const_mul 4).add (h1.pow 2)).sqrt
    rw [show (0 : ℝ) = √(4 * 0 + 0 ^ 2) by simp]
    refine h3.congr fun r => ?_
    unfold exi_112
    congr 1
    ring
  have h4 := (((h2.const_mul 8).add ((h2.pow 2).const_mul 4)).sqrt).const_mul 3
  show Tendsto (fun r => 3 * √(8 * exi_112 n r + 4 * exi_112 n r ^ 2)) atTop (𝓝 0)
  convert h4 using 2
  simp

end Ari_102.number_field_zeta_condition
