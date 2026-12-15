module

public import P.SqrtLePrimeMeasureBound_M14040
import P.ScaleRadiusOneIff_M73340
import P.DistNormalizeLeOfZero_M88122

namespace Ari_102.CompatibleLevelOperators.Ari_102.PrimeLocalAnalysis
export _root_.Ari_102.PrimeLocalAnalysis (UniformBoxBounds filtration_level_condition IsRat hol_101 paired_integrals_unit pairwise_projective_cross_products_ne_1)
export _root_.Ari_102.PrimeLocalAnalysis (projective_point_matrix_coe projective_point_det_ne_zero eventually_tuple_exception_bound dist_le_of_rare_residue_error dist_map_to_residue_field_le residue_map_preserves_invariants)
export _root_.Ari_102.PrimeLocalAnalysis (scale_radius_map_residue)
end Ari_102.CompatibleLevelOperators.Ari_102.PrimeLocalAnalysis
namespace Ari_102.CompatibleLevelOperators.Ari_102.PrimeLocalAnalysis.IsRat
export _root_.Ari_102.PrimeLocalAnalysis.IsRat (exists_maximal_ideal_of_valuation)
end Ari_102.CompatibleLevelOperators.Ari_102.PrimeLocalAnalysis.IsRat
namespace Ari_102.CompatibleLevelOperators.Ari_102.PrimeLocalAnalysis.Sc
export _root_.Ari_102.PrimeLocalAnalysis.Sc (inu_100)
end Ari_102.CompatibleLevelOperators.Ari_102.PrimeLocalAnalysis.Sc
namespace Ari_102.CompatibleLevelOperators
end Ari_102.CompatibleLevelOperators
open Ari_102.CompatibleLevelOperators

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Ari_102.CompatibleLevelOperators.Ari_102.PrimeLocalAnalysis.Lift
open _root_.Ari_102 _root_.Ari_102.PrimeLocalAnalysis
open MetricCone
section Data
variable {K : Type} [Field K] {M : Fin_101.{0} K}
def bounded_triple_data (hc : Function.Injective fun i => ((polynomial_bound_by_sixth_power i : ℤ) : K)) (z : Fin 3 → M.F) (ρ : ℕ)
    (h : ∀ v, weighted_atlas_transform.is_bounded_integral_filtration (z v) ρ) : weighted_atlas_transform.Data_1 M 3 where
  g v := weighted_atlas_transform.projective_point_matrix (((polynomial_bound_by_sixth_power v : ℤ) : K) : OnePoint K)
  det _ := projective_point_det_ne_zero _
  exists_uniform_weight_relation := pairwise_projective_cross_products_ne_1 hc
  z := z
  R _ := ρ
  int := h
variable {hc : Function.Injective fun i => ((polynomial_bound_by_sixth_power i : ℤ) : K)} {z : Fin 3 → M.F} {ρ : ℕ}
  {h : ∀ v, weighted_atlas_transform.is_bounded_integral_filtration (z v) ρ}
theorem triple_radius_eq : (bounded_triple_data hc z ρ h).arithmetic_compatibility_of_three_comparisons = 3 * ρ := by
  simp [weighted_atlas_transform.Data_1.arithmetic_compatibility_of_three_comparisons, bounded_triple_data]
def vertex_matrix (v : Fin 3) : Matrix (Fin 2) (Fin 2) ℤ := !![1, -(polynomial_bound_by_sixth_power v : ℤ); 0, 1]
theorem bounded_triple_matrix_eq_cast (v : Fin 3) : (bounded_triple_data hc z ρ h).g v = cast_int_matrix K (vertex_matrix v) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [bounded_triple_data, vertex_matrix, projective_point_matrix_coe, cast_int_matrix]
theorem vertex_size_le_one (v : Fin 3) : valued_linear_size (vertex_matrix v) ≤ 3 := by
  refine Finset.sup_le fun ⟨i, j⟩ _ => ?_
  fin_cases v <;> fin_cases i <;> fin_cases j <;> simp [vertex_matrix, polynomial_bound_by_sixth_power]
theorem six_one_pair_ne_zero : ((((6 : ℤ) : K), ((1 : ℤ) : K)) : K × K) ≠ 0 := by
  simp [Prod.ext_iff]
theorem bounded_triple_uniform_criterion (abv_100 : ∀ v, ((6 - polynomial_bound_by_sixth_power v : ℤ) : K) ≠ 0) :
    (bounded_triple_data hc z ρ h).uniform_polynomial_criterion (((6 : ℤ) : K), ((1 : ℤ) : K)) :=
  ⟨six_one_pair_ne_zero, fun v => by simpa [weighted_atlas_transform.Data_1.polynomial_expression_bound_map_of_monomials, bounded_triple_data, projective_point_matrix_coe, sub_eq_add_neg] using abv_100 v⟩
theorem filtration_level_of_bounded_integral {y : M.F} (h : weighted_atlas_transform.is_bounded_integral_filtration y ρ) : filtration_level_condition y ρ := by
  refine ⟨h.2.1, fun a ha => le_bot_iff.1 ?_⟩
  have lt : (ρ : ℤ) < ⌈a⌉ := Int.lt_ceil.2 (by exact_mod_cast ha)
  rw [h.1 a, ← h.2.2]
  exact y.anti (by exact_mod_cast lt)
theorem orbit_weight_le_sum [Infinite K] (hM : M.paired_integrals_eq_diagonal = 1) {p : K × K} (hp : p ≠ 0) :
    isi_100 ((bounded_triple_data hc z ρ h).exi_107.exi_113 p) ≤ ∑ v, isi_100 (z v) := by
  have bounded_integral_filtration_1 : weighted_atlas_transform.is_bounded_integral_filtration (0 : M.F) 0 :=
    ⟨fun a => by simp [Mri_100.zero_step, Int.ceil_le], by simp [Mri_100.zero_step],
      by simp [Mri_100.zero_step]⟩
  let D₀ : weighted_atlas_transform.Data_1 M 3 := { bounded_triple_data hc z ρ h with
    z := fun _ => 0, R := fun _ => 0, int := fun _ => bounded_integral_filtration_1 }
  obtain ⟨e, top, bot⟩ : weighted_atlas_transform.is_bounded_integral_filtration (D₀.exi_107.exi_113 p) 0 := by
    simpa [weighted_atlas_transform.Data_1.arithmetic_compatibility_of_three_comparisons, D₀] using D₀.integral_filtration_at_infty hp
  simp only [Nat.cast_zero, neg_zero, zero_add] at top bot
  have zero : D₀.exi_107.exi_113 p = 0 := Mri_100.ext <| funext fun a => by
    rw [Mri_100.zero_step]
    split_ifs with ha
    · exact top_le_iff.1 (top ▸ (D₀.exi_107.exi_113 p).anti ha)
    · have : (0 : ℤ) < ⌈a⌉ := Int.lt_ceil.2 (by exact_mod_cast not_le.1 ha)
      rw [e a]
      have one : (1 : ℝ) ≤ ((⌈a⌉ : ℤ) : ℝ) := by exact_mod_cast (show (1 : ℤ) ≤ ⌈a⌉ by omega)
      exact le_bot_iff.1 (bot ▸ (D₀.exi_107.exi_113 p).anti one)
  have exists_eval_growth_lipschitz := weighted_atlas_transform.dist_eval_le_sum_dist (bounded_triple_data hc z ρ h) D₀ rfl p hp
  rw [zero] at exists_eval_growth_lipschitz
  simpa [isi_100, D₀, bounded_triple_data] using exists_eval_growth_lipschitz
end Data
theorem dist_normalized_eq_abs_shift {L : Type*} [CompleteValuedLattice L] (hL : paired_integrals_eq_diagonal L = 1) (x : Mri_100 L) :
    dist x.exists_maximal_ideal_of_valuation x = |x.mul_volume_ball_le_lintegral_of_circle_average| := by
  have sq := Mri_100.dist_sq_eq_base_add_coord_sq hL x.exists_maximal_ideal_of_valuation x
  rw [Mri_100.valuation_projection_idem hL, dist_self, Mri_100.filtration_invariant_eq_zero hL] at sq
  rw [← Real.sqrt_sq dist_nonneg, sq]
  simp [Real.sqrt_sq_eq_abs]
variable {A : DenseRationalPlaceSystem} {d : SubspaceDegree A} {C : ℝ} {C₀ : ℕ}
theorem map_residue_centered (P) (y : A.M.F) : A.map_105 P y.exists_maximal_ideal_of_valuation = (A.map_105 P y).exists_maximal_ideal_of_valuation := by
  rw [Mri_100.exists_maximal_ideal_of_valuation, Mri_100.exists_maximal_ideal_of_valuation, (residue_map_preserves_invariants P y).1]; rfl
theorem rational_cast_index_injective : Function.Injective fun i => ((polynomial_bound_by_sixth_power i : ℤ) : ℚ) := by
  intro i j e; fin_cases i <;> fin_cases j <;> first | rfl | norm_num [polynomial_bound_by_sixth_power] at e
theorem six_sub_index_rat_ne_zero (v : Fin 3) : ((6 - polynomial_bound_by_sixth_power v : ℤ) : ℚ) ≠ 0 := by
  fin_cases v <;> norm_num [polynomial_bound_by_sixth_power]
theorem six_sub_index_mod_prime_ne_zero (P : Nat.Primes) (hP : 7 ≤ P.1) (v : Fin 3) :
    ((6 - polynomial_bound_by_sixth_power v : ℤ) : prime_field_alg_closure P) ≠ 0 := by
  rw [Ne, CharP.intCast_eq_zero_iff (prime_field_alg_closure P) P.1]
  have pos : (0 : ℤ) < 6 - polynomial_bound_by_sixth_power v := by fin_cases v <;> simp [polynomial_bound_by_sixth_power]
  exact fun d => by have := Int.le_of_dvd pos d; omega
def integral_tuple_of_bounds (z : Fin 3 → A.M.F) (ρ : ℕ) (h : ∀ v, weighted_atlas_transform.is_bounded_integral_filtration (z v) ρ) (fin : ∀ v, A.type_a_weight_parity_condition (z v)) :
    DenseRationalPlaceSystem.IntegralUnimodularTuple A 3 :=
  ⟨bounded_triple_data rational_cast_index_injective z ρ h, vertex_matrix, bounded_triple_matrix_eq_cast, fun v => by simp [vertex_matrix], fin, 3, vertex_size_le_one⟩
section Exact
variable {z : Fin 3 → A.M.F} {ρ : ℕ} (h : ∀ v, weighted_atlas_transform.is_bounded_integral_filtration (z v) ρ) (fin : ∀ v, A.type_a_weight_parity_condition (z v))
theorem tuple_bound_eq_three_mul : (integral_tuple_of_bounds z ρ h fin).arithmetic_compatibility_of_three_comparisons = 3 * ρ := triple_radius_eq (hc := rational_cast_index_injective)
theorem integral_tuple_uniform_criterion : (integral_tuple_of_bounds z ρ h fin).uniform_polynomial_criterion (eventually_bounded_family_relation_of_mem_adjoin (6, 1)) := bounded_triple_uniform_criterion (hc := rational_cast_index_injective) six_sub_index_rat_ne_zero
theorem exceptional_fiber_le_sum_local_weights : filtration_level_condition ((integral_tuple_of_bounds z ρ h fin).exi_113 (eventually_bounded_family_relation_of_mem_adjoin (6, 1))) (3 * ρ : ℕ) ∧
    ((integral_tuple_of_bounds z ρ h fin).exi_113 (eventually_bounded_family_relation_of_mem_adjoin (6, 1))).mul_volume_ball_le_lintegral_of_circle_average = ∑ v, (z v).mul_volume_ball_le_lintegral_of_circle_average ∧
    isi_100 ((integral_tuple_of_bounds z ρ h fin).exi_113 (eventually_bounded_family_relation_of_mem_adjoin (6, 1))) ≤ ∑ v, isi_100 (z v) := by
  have off := integral_tuple_uniform_criterion h fin
  rw [← (integral_tuple_of_bounds z ρ h fin).fiber_value_eq_of_criterion off]
  have range := filtration_level_of_bounded_integral ((integral_tuple_of_bounds z ρ h fin).integral_filtration_at_infty off.1)
  rw [tuple_bound_eq_three_mul] at range
  exact ⟨range, (integral_tuple_of_bounds z ρ h fin).projection_weight_eq_sum_1 off.1, orbit_weight_le_sum (hc := rational_cast_index_injective) A.mass off.1⟩
end Exact
theorem exceptional_fiber_le_sum_divisors (hA : UniformBoxBounds d C) {z : Fin 3 → A.M.F} {ρ : ℕ} (h : ∀ v, weighted_atlas_transform.is_bounded_integral_filtration (z v) ρ)
    (fin : ∀ v, A.type_a_weight_parity_condition (z v)) {r : ℝ} (h1 : 1 ≤ r) (hr : (3 * ρ : ℕ) ≤ r) :
    d.D ((integral_tuple_of_bounds z ρ h fin).exi_113 (eventually_bounded_family_relation_of_mem_adjoin (6, 1))) ≤ ∑ v, d.D (z v) + (6 + 6 * C) * r ^ 3 := by
  have law := hA.log_bound_5 (integral_tuple_of_bounds z ρ h fin) (6, 1) isCoprime_one_right (integral_tuple_uniform_criterion h fin)
  have H : ((integral_tuple_of_bounds z ρ h fin).H : ℝ) = 3 := by simp [integral_tuple_of_bounds]
  rw [H, tuple_bound_eq_three_mul, show ht (6, 1) = Real.log 6 by simp [ht]] at law
  push_cast at law hr
  have height_succ_le_pow_two := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 6 by norm_num)
  have lx := Real.log_le_self (show (0 : ℝ) ≤ 2 * 3 * (3 * ρ) by positivity)
  have sq := pow_le_pow_left₀ (by positivity : (0 : ℝ) ≤ 3 * ρ) hr 2
  have add_le_mul_add_div : r ^ 2 ≤ r ^ 3 := pow_le_pow_right₀ h1 (by norm_num)
  have t1 : (3 * ρ : ℝ) ^ 2 * Real.log 6 ≤ 6 * r ^ 3 := by
    nlinarith [Real.log_nonneg (show (1 : ℝ) ≤ 6 by norm_num)]
  have t2 : (3 * ρ : ℝ) ^ 2 * Real.log (2 * 3 * (3 * ρ)) ≤ 6 * r ^ 3 := by
    nlinarith [mul_le_mul_of_nonneg_left lx (sq_nonneg (3 * ρ : ℝ))]
  have matrix_submodule_bound_combined := mul_le_mul_of_nonneg_left t2 hA.nonneg
  have bounded_complexity_polynomial_locus : ∑ v, d.D ((integral_tuple_of_bounds z ρ h fin).z v) = ∑ v, d.D (z v) := rfl
  linarith
private theorem prime_field_cast_injective (P : Nat.Primes) (hP : 7 ≤ P.1) :
    Function.Injective fun i => ((polynomial_bound_by_sixth_power i : ℤ) : prime_field_alg_closure P) := fun i j e => by
  have d : ((polynomial_bound_by_sixth_power i - polynomial_bound_by_sixth_power j : ℤ) : prime_field_alg_closure P) = 0 := by rw [Int.cast_sub, sub_eq_zero]; exact e
  rw [CharP.intCast_eq_zero_iff (prime_field_alg_closure P) P.1] at d
  have b : ∀ i, polynomial_bound_by_sixth_power i ≤ 3 := by decide
  have := Int.eq_zero_of_abs_lt_dvd d (by have := b i; have := b j; rw [abs_lt]; omega)
  exact (by decide : Function.Injective polynomial_bound_by_sixth_power) (by omega)
theorem exists_specialization_with_polynomial_criterion (P : Nat.Primes) (hP : 7 ≤ P.1) {z : Fin 3 → A.M.F} {ρ : ℕ}
    (h : ∀ v, weighted_atlas_transform.is_bounded_integral_filtration (z v) ρ) (fin : ∀ v, A.type_a_weight_parity_condition (z v)) :
    ∃ E' : weighted_atlas_transform.Data_1 (A.res P).M 3, (integral_tuple_of_bounds z ρ h fin).IsValuationRingSpecialization P E' ∧
      E'.uniform_polynomial_criterion ((6 : ℤ), (1 : ℤ)) ∧ E'.exi_113 ((6 : ℤ), (1 : ℤ)) =
        int_109 (K := AlgebraicClosure (ZMod P)) P (fun v => (polynomial_bound_by_sixth_power v : ℤ))
          (fun v => A.map_105 P (z v)) 6 := by
  have : Fact P.1.Prime := ⟨P.2⟩
  have hc := prime_field_cast_injective P hP
  have int : ∀ v, weighted_atlas_transform.is_bounded_integral_filtration (A.map_105 P (z v)) ρ := fun v =>
    have r := (scale_radius_map_residue P (δ := 0)).1 (filtration_level_of_bounded_integral (h v))
    ⟨fun a => congrArg (A.red P) ((h v).1 a), r.1, r.2 _ (by linarith)⟩
  have off := bounded_triple_uniform_criterion (hc := hc) (z := fun v => A.map_105 P (z v)) (h := int) (six_sub_index_mod_prime_ne_zero P hP)
  refine ⟨bounded_triple_data hc _ ρ int, ⟨bounded_triple_matrix_eq_cast, fun v => rfl, rfl⟩, off, ?_⟩
  rw [← weighted_atlas_transform.Data_1.fiber_value_eq_of_criterion _ off, Int.cast_one]
  exact (diagonal_fiber_identity P hc (A.res P).mass (bounded_triple_data hc _ ρ int) (fun v => rfl) 6).symm
theorem prime_parameter_ge_seven (h₀ : 10 ≤ C₀) : ∀ᶠ s : Sc in valuation_bound_of_canonical_data, ∀ p : TupleClosureAxioms C₀ s.J, 7 ≤ p.1.1 := by
  filter_upwards [eventually_le_scale 7] with s blo_104 p
  exact_mod_cast (blo_104.trans ((le_self_pow₀ (by linarith) (by omega)).trans p.2.1) : (7 : ℝ) ≤ p.1.1)
theorem uniform_box_prime_estimate (hA : UniformBoxBounds d C) (h₀ : 10 ≤ C₀) (c : ℕ) : ∃ C' : ℕ, ∀ᶠ s : Sc in valuation_bound_of_canonical_data,
    ∀ (y : Fin 3 → A.M.F) (R D : ℝ), (∀ v, IsRat d (y v) R D) → R ≤ s.lam ^ c → D ≤ s.J →
    ∃ w, IsRat d w (3 * R + 15) (3 * D + s.lam ^ C') ∧ isi_100 w ≤ ∑ v, isi_100 (y v) + 6 ∧
      hol_101 (s.inu_100 c) fun p : TupleClosureAxioms C₀ s.J => ∀ yb : Fin 3 → (A.res p.1).M.F,
        dist (A.map_105 p.1 w) (int_109 (K := AlgebraicClosure (ZMod p.1)) p.1 (fun v => (polynomial_bound_by_sixth_power v : ℤ)) yb 6) ≤
          ∑ v, dist (A.map_105 p.1 (y v)) (yb v) + 13 := by
  refine ⟨3 * c + 1, ?_⟩
  filter_upwards [eventually_tuple_exception_bound hA h₀ (c + 1), prime_parameter_ge_seven h₀, eventually_le_scale_parameter ((6 + 6 * C) * 12 ^ 3 + 100),
    eventually_le_scale 2, eventually_pos_and_antitone] with s fib place_mul_norm_pow_le_one hl blo_104 ⟨_, _, _, anti⟩ y R D hy hR hD
  have C0 := hA.nonneg
  have L1 : 100 ≤ s.lam := by nlinarith
  have CompatibleTorsionAction : 1 ≤ s.lam ^ c := one_le_pow₀ (by linarith)
  have local_pair_relation : 0 ≤ R := (hy 0).range.nonneg_of_filtration_level (paired_integrals_unit A)
  have galois_action : R + 2 * 1 ≤ ((⌈R⌉₊ + 2 : ℕ) : ℝ) := by push_cast; linarith [Nat.le_ceil R]
  have h_loc_12327 : ((⌈R⌉₊ + 2 : ℕ) : ℝ) ≤ R + 3 := by push_cast; linarith [Nat.ceil_lt_add_one local_pair_relation]
  generalize ⌈R⌉₊ + 2 = ρ at galois_action h_loc_12327
  choose z finite_of_separating_valuations prime_ideal_matrix_lift ReductionBounds nz h_arg_7819 using fun v => (hy v).modular_transition hA one_pos galois_action
  have int : ∀ v, weighted_atlas_transform.is_bounded_integral_filtration (z v) ρ := fun v =>
    ⟨fun a => by simpa using (prime_ideal_matrix_lift v).1 a, (prime_ideal_matrix_lift v).2.1, (prime_ideal_matrix_lift v).2.2 _ (by linarith)⟩
  obtain ⟨mem_adjoin_iff_exists_preimage, mean, specialized_height_data⟩ := exceptional_fiber_le_sum_local_weights int finite_of_separating_valuations
  set F := (integral_tuple_of_bounds z ρ int finite_of_separating_valuations).exi_113 (eventually_bounded_family_relation_of_mem_adjoin (6, 1)) with hF
  have h_le_1663 : |F.mul_volume_ball_le_lintegral_of_circle_average| ≤ 6 := by
    rw [mean, Fin.sum_univ_three]
    linarith [abs_add_three (z 0).mul_volume_ball_le_lintegral_of_circle_average (z 1).mul_volume_ball_le_lintegral_of_circle_average (z 2).mul_volume_ball_le_lintegral_of_circle_average, h_arg_7819 0, h_arg_7819 1, h_arg_7819 2]
  have h_loc_21373 : ∀ v, isi_100 (z v) ≤ isi_100 (y v) + 2 := fun v => by
    unfold isi_100; linarith [nz v, dist_triangle (z v) (y v) 0]
  have h_loc_16628 := exceptional_fiber_le_sum_divisors hA int finite_of_separating_valuations (r := 12 * s.lam ^ c) (by linarith) (by push_cast; linarith)
  have exi_138 : (6 + 6 * C) * (12 * s.lam ^ c) ^ 3 ≤ s.lam ^ (3 * c + 1) :=
    calc (6 + 6 * C) * (12 * s.lam ^ c) ^ 3 = (6 + 6 * C) * 12 ^ 3 * s.lam ^ (3 * c) := by ring
      _ ≤ s.lam * s.lam ^ (3 * c) := by gcongr; linarith
      _ = s.lam ^ (3 * c + 1) := by ring
  have up : 100 * s.lam ^ c ≤ s.lam ^ (c + 1) := by rw [pow_succ]; nlinarith
  have H : ((integral_tuple_of_bounds z ρ int finite_of_separating_valuations).H : ℝ) = 3 := by simp [integral_tuple_of_bounds]
  have field_condition_of_adjoint_spectrum := fib (integral_tuple_of_bounds z ρ int finite_of_separating_valuations) (by rw [tuple_bound_eq_three_mul]; push_cast; linarith)
    (by rw [H, tuple_bound_eq_three_mul]; push_cast
        linarith [Real.log_le_self (by positivity : (0 : ℝ) ≤ 2 * 3 * (3 * ρ))])
    (show ∑ v, d.D (z v) ≤ s.J ^ 4 by
      rw [Fin.sum_univ_three]; nlinarith [ReductionBounds 0, ReductionBounds 1, ReductionBounds 2, pow_le_pow_left₀ (by norm_num) blo_104 3])
  refine ⟨F.exists_maximal_ideal_of_valuation, (IsRat.exists_maximal_ideal_of_valuation hA (DenseRationalPlaceSystem.weight_parity_transform _ finite_of_separating_valuations _) mem_adjoin_iff_exists_preimage).mono (by rw [← hF]; push_cast; linarith)
    (by rw [Fin.sum_univ_three] at h_loc_16628; linarith [ReductionBounds 0, ReductionBounds 1, ReductionBounds 2]), ?_,
    field_condition_of_adjoint_spectrum.mono (anti (Nat.le_succ c)) fun p hp yb => ?_⟩
  · rw [Fin.sum_univ_three] at specialized_height_data ⊢
    linarith [h_loc_21373 0, h_loc_21373 1, h_loc_21373 2, Mri_100.size_le_of_bounded_filtration (paired_integrals_unit A) F]
  have : Fact p.1.1.Prime := ⟨p.1.2⟩
  obtain ⟨E', red, off, eq⟩ := exists_specialization_with_polynomial_criterion p.1 (place_mul_norm_pow_le_one p) int finite_of_separating_valuations
  have mab_100 : dist (A.map_105 p.1 F) (E'.exi_113 ((6 : ℤ), (1 : ℤ))) ≤ s.inu_100 (c + 1) := hp E' red (6, 1) off
  have exists_eval_growth_lipschitz := dist_interpolate_int_le_sum p.1 (prime_field_cast_injective p.1 (place_mul_norm_pow_le_one p)) (fun v => A.map_105 p.1 (z v)) yb 6
  have prime_dvd_of_deriv_eq_zero_of_residue_eq_zero := dist_normalized_eq_abs_shift (show paired_integrals_eq_diagonal ((A.res p.1).M.Sub Unit) = 1 from (A.res p.1).mass)
    (A.map_105 p.1 F)
  rw [(residue_map_preserves_invariants p.1 F).1] at prime_dvd_of_deriv_eq_zero_of_residue_eq_zero
  rw [eq] at mab_100
  have exi_200 : ∀ v, dist (A.map_105 p.1 (z v)) (yb v) ≤ dist (A.map_105 p.1 (y v)) (yb v) + 2 := fun v => by
    linarith [dist_triangle (A.map_105 p.1 (z v)) (A.map_105 p.1 (y v)) (yb v), dist_map_to_residue_field_le p.1 (z v) (y v),
      nz v]
  have ti1 : s.inu_100 (c + 1) ≤ 1 := (anti (Nat.zero_le _)).trans (by simp [Sc.inu_100])
  rw [map_residue_centered, Fin.sum_univ_three]
  rw [Fin.sum_univ_three] at exists_eval_growth_lipschitz
  linarith [dist_triangle4 (A.map_105 p.1 F).exists_maximal_ideal_of_valuation (A.map_105 p.1 F) (int_109 (K := AlgebraicClosure (ZMod p.1))
    p.1 (fun v => (polynomial_bound_by_sixth_power v : ℤ)) (fun v => A.map_105 p.1 (z v)) 6)
    (int_109 (K := AlgebraicClosure (ZMod p.1)) p.1 (fun v => (polynomial_bound_by_sixth_power v : ℤ)) yb 6), exi_200 0, exi_200 1, exi_200 2]
end Ari_102.CompatibleLevelOperators.Ari_102.PrimeLocalAnalysis.Lift
