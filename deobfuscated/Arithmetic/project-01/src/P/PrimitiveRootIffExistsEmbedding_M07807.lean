import P.ThetaValueTable_M75688
import P.ExistsPolynomialRelationsOfIntegral_M24090

namespace NumberFieldEmbeddings_1

open ComplexArithmetic.K ComplexArithmetic.K.AdjointGeneratingTriple Matrix Eff_100 finite_place_sum.K

def stage_size_1 (s g L i : ℕ) : ℕ := L / s ^ g / s ^ i % s

def stage_degree (s g L i : ℕ) : ℕ := L % s ^ g / s ^ i % s

def polynomial_complexity_bound (s g : ℕ) (f f' : ℕ → ℕ) : ℕ :=
  ((List.range g).map fun i => f' i * s ^ i).sum + s ^ g * ((List.range g).map fun i => f i * s ^ i).sum

def integral_weight_bound (g N M : ℕ) {R : Type} [CommRing R] (ζ : R) (W : ℕ → ℕ → R) (L B : ℕ) : Prop :=
  let u := fun i => M / N * stage_size_1 N g B i
  let u' := fun i => M / N * stage_degree N g B i
  let l := stage_size_1 (N * M) g L
  let l' := stage_degree (N * M) g L
  W L B * ζ ^ ((List.range g).map fun i => u' i * l i + M * ((l i + u i) / M * ((l' i + u' i) % M))).sum =
    ζ ^ ((List.range g).map fun i => u i * l' i + M ^ 2 * ((l i + u i) / M * ((l' i + u' i) / M)) +
      M * ((l' i + u' i) / M * ((l i + u i) % M))).sum *
        W (polynomial_complexity_bound (N * M) g (fun i => (l i + u i) % M) fun i => (l' i + u' i) % M) 0

variable {g N M s : ℕ}

theorem list_range_sum_eq_finset_sum_3 (f : ℕ → ℕ) : ((List.range g).map f).sum = ∑ i : Fin g, f i := Finset.sum_range f

theorem relation_index_spec (b : FiniteRelationWitnesses (Fin g) s) (i : Fin g) :
    stage_size_1 s g (relation_index_1 b) i = b.1 i ∧ stage_degree s g (relation_index_1 b) i = b.2 i :=
  ⟨congrArg (fun c : FiniteRelationWitnesses (Fin g) s => (c.1 i : ℕ)) ((reindex_sigma_of_admissible g s).symm_apply_apply b),
    congrArg (fun c : FiniteRelationWitnesses (Fin g) s => (c.2 i : ℕ)) ((reindex_sigma_of_admissible g s).symm_apply_apply b)⟩

theorem complexity_eq_relation_index {f f' : ℕ → ℕ} (b : FiniteRelationWitnesses (Fin g) s) (h : ∀ i : Fin g, f i = b.1 i ∧ f' i = b.2 i) :
    polynomial_complexity_bound s g f f' = relation_index_1 b := by
  simp [polynomial_complexity_bound, list_range_sum_eq_finset_sum_3, relation_index_1, finFunctionFinEquiv_apply, h]

theorem theta_relation_of_dvd_level [NeZero M] (hM : N ∣ M) {Ω : Matrix (Fin g) (Fin g) ℂ} (h : Adj_101 Ω) {W : ℕ → ℕ → ℂ}
    (distance_sq_extrapolation_bound : ∀ r : FiniteRelationWitnesses (Fin g) M, theta_coefficient M Ω r = W (polynomial_complexity_bound (N * M) g (stage_size_1 M g (relation_index_1 r))
      (stage_degree M g (relation_index_1 r))) 0) (l : FiniteRelationWitnesses (Fin g) (N * M)) (b : FiniteRelationWitnesses (Fin g) N) :
    integral_weight_bound g N M (ex (1 / M ^ 2)) W (relation_index_1 l) (relation_index_1 b) ↔
      exi_109 N Ω (torsion_card_le_degree_pow M (up l)) b = W (relation_index_1 l) (relation_index_1 b) := by
  obtain ⟨j, hj⟩ := hM
  have N₀ : N ≠ 0 := left_ne_zero_of_mul (hj ▸ NeZero.ne M)
  have N₁ : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 N₀
  have M₁ : (M : ℝ) ≠ 0 := NeZero.ne _
  have M₂ : (M : ℂ) ≠ 0 := NeZero.ne _
  have d : M / N = j := by rw [hj, Nat.mul_div_cancel_left _ N₀.bot_lt]
  let r : FiniteRelationWitnesses (Fin g) M := (fun i => Fin.ofNat M (l.1 i + j * b.1 i), fun i => Fin.ofNat M (l.2 i + j * b.2 i))
  let q : (Fin g → ℤ) × (Fin g → ℤ) :=
    (fun i => ((l.1 i + j * b.1 i) / M : ℕ), fun i => ((l.2 i + j * b.2 i) / M : ℕ))
  have exists_valuation_extension_adjoin (c : ℕ) : (c : ℝ) / N = j * c / M := by
    rw [div_eq_div_iff N₁ M₁, hj]
    push_cast
    ring
  have one (a c : ℕ) : (M : ℝ)⁻¹ * ((a : ℤ) : ℝ) + c / N = ((a + j * c) % M : ℕ) / M + (((a + j * c) / M : ℕ) : ℤ) := by
    have : (((a + j * c) % M : ℕ) : ℝ) + M * ((a + j * c) / M : ℕ) = a + j * c := by exact_mod_cast Nat.mod_add_div _ M
    rw [exists_valuation_extension_adjoin, Int.cast_natCast, Int.cast_natCast]
    field_simp
    linarith
  have e : torsion_card_le_degree_pow M (up l) + field_range_le_of_ratios_generate b = field_range_le_of_ratios_generate r + exists_kernel_vector_or_bounded_multiplier q := Prod.ext (funext fun i => one _ _) (funext fun i => one _ _)
  have power (n : ℕ) (t : ℂ) : ex t ^ n = ex (n * t) := by rw [ex, ex, ← Complex.exp_nat_mul, mul_left_comm]
  have col := distance_sq_extrapolation_bound r
  simp only [polynomial_complexity_bound, list_range_sum_eq_finset_sum_3, relation_index_spec] at col
  simp only [integral_weight_bound, polynomial_complexity_bound, list_range_sum_eq_finset_sum_3, relation_index_spec, d]
  erw [← col]
  rw [eq_comm, ← div_eq_iff (pow_ne_zero _ (ex_ne_zero_2 _))]
  refine iff_of_eq (congrArg (· = _) ?_)
  rw [div_eq_iff (pow_ne_zero _ (ex_ne_zero_2 _)), generic_point_eq_orbit_eval h, trdeg_of_independent_coordinate_polynomials, e, automorphic_norm_formula h, ← quadratic_exp_invariant_int_shift, ← determinant_product_equations_add, ← mul_assoc,
    ← determinant_product_equations_add, mul_right_comm, power, power, ← determinant_product_equations_add, theta_coefficient]
  congr 2
  simp only [sym, dotProduct, field_range_le_of_ratios_generate, exists_valuation_extension_adjoin, torsion_card_le_degree_pow, exists_kernel_vector_or_bounded_multiplier, up, q, r, Fin.val_ofNat, Prod.smul_fst, Prod.smul_snd,
    Pi.smul_apply, smul_eq_mul, Int.cast_natCast, Nat.cast_sum, Int.cast_sum, Int.cast_mul, Complex.ofReal_sub,
    Complex.ofReal_sum, Complex.ofReal_one, one_mul, Finset.sum_mul, ← Finset.sum_add_distrib,
    ← Finset.sum_sub_distrib, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  generalize (l.1 i + j * b.1 i) / M = a, (l.2 i + j * b.2 i) / M = a', (l.1 i + j * b.1 i) % M = c,
    (l.2 i + j * b.2 i) % M = c'
  push_cast
  field_simp
  ring

theorem primitive_root_iff_exists_embedding [NeZero M] {ζ : Alg_100} :
    IsPrimitiveRoot ζ (2 * M ^ 2) ↔ ∃ e : Alg_100 →+* ℂ, e ζ = ex (1 / M ^ 2) := by
  have M₂ : (M : ℂ) ≠ 0 := NeZero.ne _
  have p : IsPrimitiveRoot (ex (1 / M ^ 2)) (2 * M ^ 2) := by
    convert Complex.isPrimitiveRoot_exp _ (NeZero.ne (2 * M ^ 2)) using 1
    rw [ex]
    congr 1
    push_cast
    field_simp
  refine ⟨fun h => ?_, fun ⟨e, h⟩ => (h ▸ p).of_map_of_injective e.injective⟩
  have : Algebra.IsAlgebraic ℚ Alg_100 := AlgebraicClosure.isAlgebraic ℚ
  obtain ⟨e, he⟩ := (Algebra.IsAlgebraic.range_eval_eq_rootSet_minpoly (F := ℚ) ℂ ζ).ge (Polynomial.mem_rootSet.2
    ⟨minpoly.ne_zero (Algebra.IsIntegral.isIntegral ζ), by
      rw [← Polynomial.cyclotomic_eq_minpoly_rat h (NeZero.pos _),
        Polynomial.cyclotomic_eq_minpoly_rat p (NeZero.pos _), minpoly.aeval]⟩)
  exact ⟨e, he⟩

theorem integral_polynomial_bound_implication : ∃ D T : ℕ → ℕ, Computable D ∧ Computable T ∧ ∀ (g N M : ℕ) (W : ℕ → ℕ → Alg_100) (y : ℕ → Alg_100),
    M ≠ 0 → 8 ∣ N → N ∣ M →
    (∀ j < M ^ g * M ^ g, y j = W (polynomial_complexity_bound (N * M) g (stage_size_1 M g j) (stage_degree M g j)) 0) →
    (algebraic_coefficient_condition (g := g) (N := N) (M := M) (s := N * M) (fun l b => W (relation_index_1 l) (relation_index_1 b)) ↔
      ∃ ζ, IsPrimitiveRoot ζ (2 * M ^ 2) ∧ ((CoordinateComplexityBounds fun b => y (reindex_sigma_of_admissible g M b) ≠ 0) ∧
        BlockNormalFormConditions ζ (D (g + M)) (T (g + M)) fun b => y (reindex_sigma_of_admissible g M b)) ∧
        ∀ L < (N * M) ^ g * (N * M) ^ g, ∀ B < N ^ g * N ^ g, integral_weight_bound g N M ζ W L B) := by
  obtain ⟨D, hD, null⟩ := scalar_extension_size_bound
  obtain ⟨A, hA, -, dist_mean_fixed_projection⟩ := DifferentialGeneratingSystem.theta_row_relation_bound
  refine ⟨D, fun n => A n * (D n + 1), hD, Primrec.nat_mul.to_comp.comp hA (Computable.succ.comp hD),
    fun g N M W y M₀ h_loc_9582 hM hy => ?_⟩
  have := NeZero.mk M₀
  have : NeZero N := ⟨ne_zero_of_dvd_ne_zero M₀ hM⟩
  have val (Ω) (c : FiniteRelationWitnesses (Fin g) M) : EvenAutomorphicFunctionConditions Ω (is_dependent_over_set.chain_of_injective_reindexing (is_dependent_over_set.exists_coordinate_slice_degree_lt_three c)) = theta_coefficient M Ω c :=
    congrArg _ (by ext <;> simp [field_range_le_of_ratios_generate, is_dependent_over_set.chain_of_injective_reindexing, is_dependent_over_set.exists_coordinate_slice_degree_lt_three])
  have rule {e : Alg_100 →+* ℂ} {κ ζ} (infinite_place_bounds_1 : κ ≠ 0) (L B) :
      integral_weight_bound g N M (e ζ) (fun L B => κ * e (W L B)) L B ↔ integral_weight_bound g N M ζ W L B := by
    simp only [integral_weight_bound]
    rw [mul_assoc, mul_left_comm _ κ, mul_right_inj' infinite_place_bounds_1, ← map_pow, ← map_pow, ← map_mul, ← map_mul, e.injective.eq_iff]
  refine ⟨fun ⟨e, Ω, κ, h, infinite_place_bounds_1, w⟩ => ?_, fun ⟨ζ, p, ⟨exists_integral_regular_representation, exists_polynomial_relations_of_integral⟩, w⟩ => ?_⟩
  · obtain ⟨ε, hε⟩ := exists_algebraic_lift_ex e
    have z : e (ε (1 / M ^ 2)) = ex (1 / M ^ 2) := (hε _).trans (by simp)
    have col (r : FiniteRelationWitnesses (Fin g) M) : theta_coefficient M Ω r = κ * e (W (polynomial_complexity_bound (N * M) g (stage_size_1 M g (relation_index_1 r))
        (stage_degree M g (relation_index_1 r))) 0) := by
      have le := Nat.le_mul_of_pos_left M (NeZero.pos N)
      have := w (fun i => (r.1 i).castLE le, fun i => (r.2 i).castLE le) 0
      beta_reduce at this
      rw [generic_point_eq_orbit_eval h, trdeg_of_independent_coordinate_polynomials, show field_range_le_of_ratios_generate (0 : FiniteRelationWitnesses (Fin g) N) = 0 by ext <;> simp [field_range_le_of_ratios_generate], ← complexity_eq_relation_index (s := N * M)
        (fun i => (r.1 i).castLE le, fun i => (r.2 i).castLE le) (relation_index_spec r),
        ← complexity_eq_relation_index (f := 0) (f' := 0) 0 (by simp)] at this
      refine (congrArg (EvenAutomorphicFunctionConditions Ω) (integral_generator_mod_prime r)).trans (.trans (b := EvenAutomorphicFunctionConditions Ω (torsion_card_le_degree_pow M (up (m := N * M)
        (fun i => (r.1 i).castLE le, fun i => (r.2 i).castLE le)))) rfl ?_)
      simpa [sym, polynomial_complexity_bound, ex] using this
    have v (r : FiniteRelationWitnesses (Fin g) M) : EvenAutomorphicFunctionConditions Ω (is_dependent_over_set.chain_of_injective_reindexing (is_dependent_over_set.exists_coordinate_slice_degree_lt_three r)) = κ * e (y (reindex_sigma_of_admissible g M r)) := by
      rw [val, hy _ (reindex_sigma_of_admissible g M r).2]
      exact col r
    refine ⟨_, primitive_root_iff_exists_embedding.2 ⟨e, z⟩, ⟨fun b => (DifferentialGeneratingSystem.automorphic_norm_ne_zero_2 (h_loc_9582.trans hM) M₀ h b).imp fun c o =>
      ⟨o.1, fun q => o.2 (by rw [v, q, map_zero, mul_zero])⟩, fun l le x hx => ?_⟩, fun L hL B hB => ?_⟩
    · have := dist_mean_fixed_projection g M l (.trans (by decide) (h_loc_9582.trans hM)) M₀ (fun m => e (x m)) (fun P lt => by
        simpa only [← z, finite_place_sum.K.row, map_zpow₀, map_sum, map_mul, map_zero] using congrArg e (hx P (Nat.cast_le.2
          (lt.le.trans (Nat.mul_le_mul_left _ (Nat.succ_le_succ le)))))) Ω h
      simp only [DifferentialGeneratingSystem.integral_field_realization_norm_of_coords, v, Finset.prod_mul_distrib, mul_left_comm _ (∏ _ : Fin l, κ), ← Finset.mul_sum, ← map_prod,
        ← map_mul, ← map_sum] at this
      exact (map_eq_zero e).1 ((mul_eq_zero.1 this).resolve_left (Finset.prod_ne_zero_iff.2 fun _ _ => infinite_place_bounds_1))
    · obtain ⟨l, hl⟩ := (reindex_sigma_of_admissible g (N * M)).surjective ⟨L, hL⟩
      obtain ⟨b, hb⟩ := (reindex_sigma_of_admissible g N).surjective ⟨B, hB⟩
      obtain rfl : relation_index_1 l = L := congrArg Fin.val hl
      obtain rfl : relation_index_1 b = B := congrArg Fin.val hb
      exact (rule infinite_place_bounds_1 _ _).1 (z ▸ (theta_relation_of_dvd_level hM h col l b).2 (w l b))
  obtain ⟨e, z⟩ := primitive_root_iff_exists_embedding.1 p
  obtain ⟨κ, Ω, infinite_place_bounds_1, h, v⟩ := null g M Alg_100 e ζ z (h_loc_9582.trans hM) M₀ _ exists_integral_regular_representation fun l le x hx => exists_polynomial_relations_of_integral l le x fun P _ => hx P le_top
  exact ⟨e, Ω, κ, h, infinite_place_bounds_1, fun l b => (theta_relation_of_dvd_level (W := fun L B => κ * e (W L B)) hM h (fun r => (val Ω r).symm.trans
    ((v r).trans (congrArg (κ * e ·) (hy _ (reindex_sigma_of_admissible g M r).2)))) l b).1 (z ▸ (rule infinite_place_bounds_1 _ _).2 (w _ (reindex_sigma_of_admissible g _ l).2 _ (reindex_sigma_of_admissible g _ b).2))⟩

end NumberFieldEmbeddings_1
