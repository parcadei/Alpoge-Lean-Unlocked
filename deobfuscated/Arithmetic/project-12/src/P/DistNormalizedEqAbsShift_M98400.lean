module

public import P.SqrtLePrimeMeasureBound_M37473
import P.ScaleRadiusOneIff_M73340
import P.DistNormalizeLeOfZero_M88122

@[expose] public section

open Filter Topology MeasureTheory
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace Ari_102.PrimeLocalAnalysis.Lift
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

variable {hc : Function.Injective fun i => ((polynomial_bound_by_sixth_power i : ℤ) : K)} {z : Fin 3 → M.F} {ρ : ℕ} {h : ∀ v, weighted_atlas_transform.is_bounded_integral_filtration (z v) ρ}
theorem triple_radius_eq : (bounded_triple_data hc z ρ h).arithmetic_compatibility_of_three_comparisons = 3 * ρ := by simp [weighted_atlas_transform.Data_1.arithmetic_compatibility_of_three_comparisons, bounded_triple_data]
def vertex_matrix (v : Fin 3) : Matrix (Fin 2) (Fin 2) ℤ := !![1, -(polynomial_bound_by_sixth_power v : ℤ); 0, 1]
theorem bounded_triple_matrix_eq_cast (v : Fin 3) : (bounded_triple_data hc z ρ h).g v = cast_int_matrix K (vertex_matrix v) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [bounded_triple_data, projective_point_matrix_coe, vertex_matrix]
theorem vertex_size_le_one (v : Fin 3) : valued_linear_size (vertex_matrix v) ≤ 3 := by
  refine Finset.sup_le fun ⟨i, j⟩ _ => ?_
  fin_cases v <;> fin_cases i <;> fin_cases j <;> simp [vertex_matrix, polynomial_bound_by_sixth_power]
theorem six_one_pair_ne_zero : ((((6 : ℤ) : K), ((1 : ℤ) : K)) : K × K) ≠ 0 := fun e => by
  simpa using congrArg Prod.snd e
theorem bounded_triple_uniform_criterion (abv_100 : ∀ v, ((6 - polynomial_bound_by_sixth_power v : ℤ) : K) ≠ 0) : (bounded_triple_data hc z ρ h).uniform_polynomial_criterion (((6 : ℤ) : K), ((1 : ℤ) : K)) :=
  ⟨six_one_pair_ne_zero, fun v => by simpa [weighted_atlas_transform.Data_1.polynomial_expression_bound_map_of_monomials, bounded_triple_data, projective_point_matrix_coe, sub_eq_add_neg] using abv_100 v⟩
theorem filtration_level_of_bounded_integral {y : M.F} (h : weighted_atlas_transform.is_bounded_integral_filtration y ρ) : filtration_level_condition y ρ := (scale_radius_one_iff.2 h).2

theorem orbit_weight_le_sum [Infinite K] (hM : M.paired_integrals_eq_diagonal = 1) {p : K × K} (hp : p ≠ 0) :
    isi_100 ((bounded_triple_data hc z ρ h).exi_107.exi_113 p) ≤ ∑ v, isi_100 (z v) := by
  let D₀ := bounded_triple_data hc (fun _ => (0 : M.F)) 0 fun _ => weighted_atlas_transform.is_bounded_integral_filtration.exists_bounded_local_ideal_expansion
  have zero : isi_100 (D₀.exi_107.exi_113 p) ≤ 0 := by
    have := ((filtration_level_of_bounded_integral (D₀.integral_filtration_at_infty hp)).exists_uniform_weight_power_bound hM).1
    rwa [triple_radius_eq, mul_zero, Nat.cast_zero] at this
  have h4 := weighted_atlas_transform.dist_eval_le_sum_dist (bounded_triple_data hc z ρ h) D₀ rfl p hp
  rwa [gauge_eq_zero_iff.1 (zero.antisymm (matrix_norm_nonneg _))] at h4
end Data

theorem dist_normalized_eq_abs_shift {L : Type*} [CompleteValuedLattice L] (hL : paired_integrals_eq_diagonal L = 1) (x : Mri_100 L) : dist x.exists_maximal_ideal_of_valuation x = |x.mul_volume_ball_le_lintegral_of_circle_average| := by
  rw [← sq_eq_sq₀ dist_nonneg (abs_nonneg _), Mri_100.dist_sq_eq_base_add_coord_sq hL, Mri_100.valuation_projection_idem hL, Mri_100.filtration_invariant_eq_zero hL, sq_abs]
  simp

variable {A : DenseRationalPlaceSystem} {d : SubspaceDegree A} {C : ℝ} {C₀ : ℕ}

theorem map_residue_centered (P) (y : A.M.F) : A.map_105 P y.exists_maximal_ideal_of_valuation = (A.map_105 P y).exists_maximal_ideal_of_valuation := by
  rw [Mri_100.exists_maximal_ideal_of_valuation, Mri_100.exists_maximal_ideal_of_valuation, DenseRationalPlaceSystem.residue_map_commutes_with_scaling, DenseRationalPlaceSystem.residue_map_preserves_invariants]

theorem rational_cast_index_injective : Function.Injective fun i => ((polynomial_bound_by_sixth_power i : ℤ) : ℚ) := by
  intro i j
  fin_cases i <;> fin_cases j <;> simp [polynomial_bound_by_sixth_power]
theorem six_sub_index_rat_ne_zero (v : Fin 3) : ((6 - polynomial_bound_by_sixth_power v : ℤ) : ℚ) ≠ 0 := by fin_cases v <;> norm_num [polynomial_bound_by_sixth_power]
theorem six_sub_index_mod_prime_ne_zero (P : Nat.Primes) (hP : 7 ≤ P.1) (v : Fin 3) : ((6 - polynomial_bound_by_sixth_power v : ℤ) : prime_field_alg_closure P) ≠ 0 := by
  rw [Ne, CharP.intCast_eq_zero_iff _ P.1]
  refine fun h => absurd (Int.le_of_dvd ?_ h) ?_ <;> fin_cases v <;> simp [polynomial_bound_by_sixth_power] <;> omega

def integral_tuple_of_bounds (z : Fin 3 → A.M.F) (ρ : ℕ) (h : ∀ v, weighted_atlas_transform.is_bounded_integral_filtration (z v) ρ) (fin : ∀ v, A.type_a_weight_parity_condition (z v)) : DenseRationalPlaceSystem.IntegralUnimodularTuple A 3 :=
  ⟨bounded_triple_data rational_cast_index_injective z ρ h, vertex_matrix, bounded_triple_matrix_eq_cast, fun v => by simp [vertex_matrix], fin, 3, vertex_size_le_one⟩

section Exact
variable {z : Fin 3 → A.M.F} {ρ : ℕ} (h : ∀ v, weighted_atlas_transform.is_bounded_integral_filtration (z v) ρ) (fin : ∀ v, A.type_a_weight_parity_condition (z v))
theorem tuple_bound_eq_three_mul : (integral_tuple_of_bounds z ρ h fin).arithmetic_compatibility_of_three_comparisons = 3 * ρ := triple_radius_eq (hc := rational_cast_index_injective)
theorem integral_tuple_uniform_criterion : (integral_tuple_of_bounds z ρ h fin).uniform_polynomial_criterion (eventually_bounded_family_relation_of_mem_adjoin (6, 1)) := bounded_triple_uniform_criterion (hc := rational_cast_index_injective) six_sub_index_rat_ne_zero
theorem exceptional_fiber_le_sum_local_weights : filtration_level_condition ((integral_tuple_of_bounds z ρ h fin).exi_113 (eventually_bounded_family_relation_of_mem_adjoin (6, 1))) (3 * ρ : ℕ) ∧
    ((integral_tuple_of_bounds z ρ h fin).exi_113 (eventually_bounded_family_relation_of_mem_adjoin (6, 1))).mul_volume_ball_le_lintegral_of_circle_average = ∑ v, (z v).mul_volume_ball_le_lintegral_of_circle_average ∧
    isi_100 ((integral_tuple_of_bounds z ρ h fin).exi_113 (eventually_bounded_family_relation_of_mem_adjoin (6, 1))) ≤ ∑ v, isi_100 (z v) := by
  have off := integral_tuple_uniform_criterion h fin
  rw [← weighted_atlas_transform.Data_1.fiber_value_eq_of_criterion _ off, ← tuple_bound_eq_three_mul h fin]
  exact ⟨filtration_level_of_bounded_integral (weighted_atlas_transform.Data_1.integral_filtration_at_infty _ off.1), weighted_atlas_transform.Data_1.projection_weight_eq_sum_1 _ off.1,
    orbit_weight_le_sum (hc := rational_cast_index_injective) A.mass off.1⟩
end Exact

theorem exceptional_fiber_le_sum_divisors (hA : UniformBoxBounds d C) {z : Fin 3 → A.M.F} {ρ : ℕ} (h : ∀ v, weighted_atlas_transform.is_bounded_integral_filtration (z v) ρ) (fin : ∀ v, A.type_a_weight_parity_condition (z v))
    {r : ℝ} (h1 : 1 ≤ r) (hr : (3 * ρ : ℕ) ≤ r) :
    d.D ((integral_tuple_of_bounds z ρ h fin).exi_113 (eventually_bounded_family_relation_of_mem_adjoin (6, 1))) ≤ ∑ v, d.D (z v) + (6 + 6 * C) * r ^ 3 := by
  have fixed_subfield := hA.log_bound_5 (integral_tuple_of_bounds z ρ h fin) (6, 1) isCoprime_one_right (integral_tuple_uniform_criterion h fin)
  have hC := hA.nonneg
  have h_le_409 : ht (6, 1) ≤ 6 * r := by
    have : ht (6, 1) ≤ 6 := by simpa [ht] using Real.log_le_self (x := 6) (by norm_num)
    linarith
  have log : Real.log (2 * ((3 : ℕ) : ℝ) * (3 * ρ : ℕ)) ≤ 6 * r := by
    refine (Real.log_le_self (by positivity)).trans ?_
    push_cast at hr ⊢
    linarith
  rw [tuple_bound_eq_three_mul] at fixed_subfield
  refine fixed_subfield.trans ?_
  have a₁ : ((3 * ρ : ℕ) : ℝ) ^ 2 * ht (6, 1) ≤ r ^ 2 * (6 * r) :=
    (mul_le_mul_of_nonneg_left h_le_409 (sq_nonneg _)).trans (by gcongr)
  have a₂ : C * ((3 * ρ : ℕ) : ℝ) ^ 2 * Real.log (2 * ((3 : ℕ) : ℝ) * (3 * ρ : ℕ)) ≤ C * r ^ 2 * (6 * r) :=
    (mul_le_mul_of_nonneg_left log (by positivity)).trans (by gcongr)
  change ∑ v, d.D (z v) + _ + C * _ * Real.log (2 * ((3 : ℕ) : ℝ) * _) ≤ _
  linarith

theorem exists_specialization_with_polynomial_criterion (P : Nat.Primes) (hP : 7 ≤ P.1) {z : Fin 3 → A.M.F} {ρ : ℕ} (h : ∀ v, weighted_atlas_transform.is_bounded_integral_filtration (z v) ρ)
    (fin : ∀ v, A.type_a_weight_parity_condition (z v)) : ∃ E' : weighted_atlas_transform.Data_1 (A.res P).M 3, (integral_tuple_of_bounds z ρ h fin).IsValuationRingSpecialization P E' ∧
      E'.uniform_polynomial_criterion ((6 : ℤ), (1 : ℤ)) ∧ E'.exi_113 ((6 : ℤ), (1 : ℤ)) =
        int_109 (K := AlgebraicClosure (ZMod P)) P (fun v => (polynomial_bound_by_sixth_power v : ℤ)) (fun v => A.map_105 P (z v)) 6 := by
  let E' := bounded_triple_data (int_cast_injective_of_seven_le hP) (fun v => A.map_105 P (z v)) ρ fun v => DenseRationalPlaceSystem.bounded_filtration_map_residue P (h v)
  have off : E'.uniform_polynomial_criterion ((6 : ℤ), (1 : ℤ)) := bounded_triple_uniform_criterion (six_sub_index_mod_prime_ne_zero P hP)
  refine ⟨E', ⟨bounded_triple_matrix_eq_cast, fun _ => rfl, rfl⟩, off, ?_⟩
  rw [← E'.fiber_value_eq_of_criterion off, Int.cast_one]
  exact (diagonal_fiber_identity P (int_cast_injective_of_seven_le hP) (A.res P).mass E' (fun _ => rfl) 6).symm

theorem prime_parameter_ge_seven (h₀ : 10 ≤ C₀) : ∀ᶠ s : Sc in valuation_bound_of_canonical_data, ∀ p : TupleClosureAxioms C₀ s.J, 7 ≤ p.1.1 := by
  filter_upwards [eventually_le_scale 7] with s blo_104 p
  exact_mod_cast (blo_104.trans (le_self_pow₀ (by linarith) (by omega))).trans p.2.1

theorem uniform_box_prime_estimate (hA : UniformBoxBounds d C) (h₀ : 10 ≤ C₀) (c : ℕ) : ∃ C' : ℕ, ∀ᶠ s : Sc in valuation_bound_of_canonical_data, ∀ (y : Fin 3 → A.M.F) (R D : ℝ),
    (∀ v, IsRat d (y v) R D) → R ≤ s.lam ^ c → D ≤ s.J →
    ∃ w, IsRat d w (3 * R + 15) (3 * D + s.lam ^ C') ∧ isi_100 w ≤ ∑ v, isi_100 (y v) + 6 ∧
      hol_101 (s.inu_100 c) fun p : TupleClosureAxioms C₀ s.J => ∀ yb : Fin 3 → (A.res p.1).M.F,
        dist (A.map_105 p.1 w) (int_109 (K := AlgebraicClosure (ZMod p.1)) p.1 (fun v => (polynomial_bound_by_sixth_power v : ℤ)) yb 6) ≤
          ∑ v, dist (A.map_105 p.1 (y v)) (yb v) + 13 := by
  refine ⟨3 * (c + 1) + 1, ?_⟩
  filter_upwards [eventually_tuple_exception_bound hA h₀ (c + 2), prime_parameter_ge_seven h₀, eventually_le_scale_parameter 18, eventually_le_scale_parameter (6 + 6 * C), eventually_le_scale 3, eventually_pos_and_antitone]
    with s fib place_mul_norm_pow_le_one hl h_loc_11375 blo_104 ⟨_, _, _, anti⟩ y R D hy hR hD
  have local_pair_relation : 0 ≤ R := (matrix_norm_nonneg _).trans ((hy 0).range.exists_uniform_weight_power_bound A.mass).1
  have h1 : 1 ≤ s.lam ^ c := one_le_pow₀ (by linarith)
  set ρ := ⌈R⌉₊ + 2 with hρ
  have h_loc_24355 : (ρ : ℝ) ≤ R + 3 := by
    rw [hρ]
    push_cast
    linarith [Nat.ceil_lt_add_one local_pair_relation]
  choose z fin relation_term_weight ht mab_100 mean using fun v => (hy v).modular_transition hA (R' := ρ) one_pos (by
    rw [hρ]
    push_cast
    linarith [Nat.le_ceil R])
  have int : ∀ v, weighted_atlas_transform.is_bounded_integral_filtration (z v) ρ := fun v => scale_radius_one_iff.1 (relation_term_weight v)
  obtain ⟨range, h_arg_3892, h_arg_6889⟩ := exceptional_fiber_le_sum_local_weights int fin
  have arithmetic_compatibility_of_three_comparisons := tuple_bound_eq_three_mul int fin
  have h_loc_197 : ((3 * ρ : ℕ) : ℝ) ≤ s.lam ^ (c + 1) := by
    push_cast
    rw [pow_succ]
    nlinarith
  have up : 18 * s.lam ^ (c + 1) ≤ s.lam ^ (c + 2) := by
    rw [pow_succ _ (c + 1), mul_comm]
    gcongr
  have h_le_7400 : ∑ v, d.D (z v) ≤ 3 * D := by
    rw [Fin.sum_univ_three]
    linarith [ht 0, ht 1, ht 2]
  have h_mem_58 := exceptional_fiber_le_sum_divisors hA int fin (one_le_pow₀ (by linarith)) h_loc_197
  set E := integral_tuple_of_bounds z ρ int fin
  have h_loc_21451 : |(E.exi_113 (eventually_bounded_family_relation_of_mem_adjoin (6, 1))).mul_volume_ball_le_lintegral_of_circle_average| ≤ 6 := by
    rw [h_arg_3892]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    rw [Fin.sum_univ_three]
    linarith [mean 0, mean 1, mean 2]
  have rat := IsRat.exists_maximal_ideal_of_valuation hA (DenseRationalPlaceSystem.weight_parity_transform E.toData_1 fin (eventually_bounded_family_relation_of_mem_adjoin (6, 1))) range
  refine ⟨_, rat.mono (by push_cast; linarith) (h_mem_58.trans (add_le_add h_le_7400 ?_)), ?_, ?_⟩
  · rw [← pow_mul, mul_comm (c + 1), pow_succ, mul_comm]
    gcongr
  · refine (Mri_100.size_le_of_bounded_filtration (L := A.M.Sub Unit) A.mass _).trans (h_arg_6889.trans ?_)
    have : ∀ v, isi_100 (z v) ≤ isi_100 (y v) + 2 := fun v => by
      linarith [dist_triangle (z v) (y v) 0, mab_100 v, show isi_100 (z v) = dist (z v) 0 from rfl,
        show isi_100 (y v) = dist (y v) 0 from rfl]
    simp only [Fin.sum_univ_three]
    linarith [this 0, this 1, this 2]
  · have exists_nonzero_power_sum : 0 ≤ s.lam ^ (c + 1) := by positivity
    have log : Real.log (2 * E.H * E.arithmetic_compatibility_of_three_comparisons) ≤ s.lam ^ (c + 2) := by
      refine (Real.log_le_self (by positivity)).trans ?_
      rw [arithmetic_compatibility_of_three_comparisons, show E.H = 3 from rfl]
      push_cast at h_loc_197 ⊢
      linarith
    have htJ : ∑ v, d.D (E.z v) ≤ s.J ^ 4 := h_le_7400.trans (by nlinarith [pow_le_pow_left₀ (by norm_num) blo_104 3])
    refine (fib E (by rw [arithmetic_compatibility_of_three_comparisons]; linarith) log htJ).mono (anti (by omega)) fun p hp yb => ?_
    obtain ⟨E', red, h_ne_zero_723, e⟩ := exists_specialization_with_polynomial_criterion p.1 (place_mul_norm_pow_le_one p) int fin
    have h₁ : dist (A.map_105 p.1 (E.exi_113 (eventually_bounded_family_relation_of_mem_adjoin (6, 1))).exists_maximal_ideal_of_valuation) (A.map_105 p.1 (E.exi_113 (eventually_bounded_family_relation_of_mem_adjoin (6, 1)))) ≤ 6 :=
      (dist_map_to_residue_field_le _ _ _).trans ((dist_normalized_eq_abs_shift (L := A.M.Sub Unit) A.mass _).trans_le h_loc_21451)
    have h₂ := (hp E' red (6, 1) h_ne_zero_723).trans (anti (Nat.zero_le _))
    have h₃ := dist_interpolate_int_le_sum p.1 (int_cast_injective_of_seven_le (place_mul_norm_pow_le_one p)) (fun v => A.map_105 p.1 (z v)) yb 6
    have h₄ : ∀ v, dist (A.map_105 p.1 (z v)) (yb v) ≤ 2 + dist (A.map_105 p.1 (y v)) (yb v) := fun v =>
      (dist_triangle _ (A.map_105 p.1 (y v)) _).trans (by linarith [dist_map_to_residue_field_le p.1 (z v) (y v), mab_100 v])
    rw [e, Sc.inu_100, pow_zero] at h₂
    refine (dist_triangle4 _ _ _ _).trans ((add_le_add_three h₁ h₂ h₃).trans ?_)
    simp only [Fin.sum_univ_three]
    linarith [h₄ 0, h₄ 1, h₄ 2]

end Ari_102.PrimeLocalAnalysis.Lift
