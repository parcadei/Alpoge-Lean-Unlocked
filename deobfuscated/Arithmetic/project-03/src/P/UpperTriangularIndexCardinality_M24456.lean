module
public import P.IdealMorphismTransport_M63213
public import P.FiniteThetaWeightSublevel_M32868
public import P.ThetaValueEqZeroShift_M24649
public import P.Bounded_M57040

@[expose] public section

noncomputable section

namespace w_arith.AbelianHeights_1.RankOneRootRelations

open Matrix Complex

variable {g M : ℕ}

private def derivation_lattice_coordinate (M : ℕ) (c : Der_100 g M) (n : Fin g → ℤ) (j : Fin g) : ℤ :=
  M * n j + ((c.1 j : ℕ) : ℤ)

private def theta_quadratic_exponent (M : ℕ) (c : Der_100 g M) (n : Fin g → ℤ) (p : upper_triangular_indices g) : ℤ :=
  derivation_lattice_coordinate M c n p.1.1 * derivation_lattice_coordinate M c n p.1.2

private def theta_multiset_coefficient (s : Multiset (Fin g)) (M : ℕ) (c : Der_100 g M) (n : Fin g → ℤ) : ℂ :=
  weighted_degree_1 s (fun j => n j + ((c.1 j : ℕ) : ℝ) / M) *
    residue_character_component M ^ (8 * ∑ j, derivation_lattice_coordinate M c n j * ((c.2 j : ℕ) : ℤ))

private theorem upper_triangular_index_cardinality (g : ℕ) : Fintype.card (upper_triangular_indices g) = lattice_pair_comparison g := by
  rw [lattice_pair_comparison, ← Fintype.card_congr (Sym2.sortEquiv (α := Fin g)), Sym2.card, Fintype.card_fin,
    Nat.choose_two_right, Nat.add_sub_cancel, mul_comm]

private theorem cast_lattice_coordinate (hM : 0 < M) (c : Der_100 g M) (n : Fin g → ℤ) (j : Fin g) :
    (derivation_lattice_coordinate M c n j : ℂ) = M * (((n j : ℝ) + ((c.1 j : ℕ) : ℝ) / M : ℝ) : ℂ) := by
  have hM' : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hM.ne'
  simp only [derivation_lattice_coordinate]
  push_cast
  field_simp

private theorem theta_exponent_triangular_1 (M : ℕ) (c : Der_100 g M) (n : Fin g → ℤ) :
    triangular_exponent_condition (theta_quadratic_exponent M c n) := by
  intro p
  simp only [theta_quadratic_exponent, diagonal_index, abs_mul]
  have h := two_mul_le_add_sq |derivation_lattice_coordinate M c n p.1.1| |derivation_lattice_coordinate M c n p.1.2|
  rw [sq_abs, sq_abs] at h
  nlinarith [h]

private theorem theta_exponent_diagonal (M : ℕ) (c : Der_100 g M) (n : Fin g → ℤ) (j : Fin g) :
    theta_quadratic_exponent M c n (diagonal_index j) = derivation_lattice_coordinate M c n j * derivation_lattice_coordinate M c n j :=
  rfl

private theorem coordinate_square_le_theta_weight (M : ℕ) (c : Der_100 g M) (n : Fin g → ℤ) (j : Fin g) :
    derivation_lattice_coordinate M c n j * derivation_lattice_coordinate M c n j ≤ triangular_index_weight_1 (theta_quadratic_exponent M c n) :=
  Finset.single_le_sum (f := fun i => derivation_lattice_coordinate M c n i * derivation_lattice_coordinate M c n i)
    (fun _ _ => mul_self_nonneg _) (Finset.mem_univ j)

private theorem finite_theta_weight_sublevel (hM : 0 < M) (c : Der_100 g M) (B : ℕ) :
    {n : Fin g → ℤ | triangular_index_weight_1 (theta_quadratic_exponent M c n) ≤ B}.Finite := by
  refine (Set.finite_Icc (fun _ => -((B : ℤ) + M)) fun _ => (B : ℤ) + M).subset fun n hn => ?_
  have hn : triangular_index_weight_1 (theta_quadratic_exponent M c n) ≤ B := hn
  have hj : ∀ j, derivation_lattice_coordinate M c n j * derivation_lattice_coordinate M c n j ≤ B := fun j =>
    (coordinate_square_le_theta_weight M c n j).trans hn
  refine ⟨fun j => ?_, fun j => ?_⟩ <;>
  · have h := hj j
    have ha : (((c.1 j : ℕ) : ℤ)) < M := Nat.cast_lt.2 (c.1 j).isLt
    have ha0 : (0 : ℤ) ≤ ((c.1 j : ℕ) : ℤ) := Nat.cast_nonneg _
    have hM1 : (1 : ℤ) ≤ M := Nat.one_le_cast.2 hM
    have hB : (0 : ℤ) ≤ B := Nat.cast_nonneg _
    have h1 := Int.le_self_sq (derivation_lattice_coordinate M c n j)
    have h2 := Int.le_self_sq (-derivation_lattice_coordinate M c n j)
    simp only [derivation_lattice_coordinate] at h h1 h2
    rcases le_or_gt 0 (n j) with form_nonneg_of_mem | form_nonneg_of_mem
    · nlinarith [mul_le_mul_of_nonneg_right hM1 form_nonneg_of_mem]
    · nlinarith [mul_le_mul_of_nonpos_right hM1 form_nonneg_of_mem.le]

private theorem theta_summand_expansion (hM : 0 < M) (s : Multiset (Fin g)) (c : Der_100 g M)
    (n : Fin g → ℤ) (x : polynomial_grid g → ℂ) :
    theta_multiset_coefficient s M c n * theta_exponential_summand M 0 (theta_quadratic_exponent M c n) x =
      weighted_degree_1 s (fun j => n j + ((c.1 j : ℕ) : ℝ) / M) *
        theta_series_lattice_term (matrix_of_coordinates x) (fun j => (0 : Fin g → ℂ) j + ((c.2 j : ℕ) : ℂ) / M)
          (fun j => n j + ((c.1 j : ℕ) : ℝ) / M) := by
  have hM' : (M : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hM.ne'
  have hA := cast_lattice_coordinate hM c n
  have h1 : 2 * Real.pi * I * ∑ p, (theta_quadratic_exponent M c n p : ℂ) * x (some p) / (M : ℂ) ^ 2 =
      Real.pi * I * ∑ p, x (some p) * (2 * ((((n p.1.1 : ℝ) + ((c.1 p.1.1 : ℕ) : ℝ) / M : ℝ) : ℂ) *
        (((n p.1.2 : ℝ) + ((c.1 p.1.2 : ℕ) : ℝ) / M : ℝ) : ℂ))) := by
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [theta_quadratic_exponent, Int.cast_mul, hA, hA]
    field_simp
  have h2 : ((8 * ∑ j, derivation_lattice_coordinate M c n j * ((c.2 j : ℕ) : ℤ) : ℤ) : ℂ) * (2 * Real.pi * I / (8 * M ^ 2)) =
      2 * Real.pi * I * ((fun j => (((n j : ℝ) + ((c.1 j : ℕ) : ℝ) / M : ℝ) : ℂ)) ⬝ᵥ
        fun j => (0 : Fin g → ℂ) j + ((c.2 j : ℕ) : ℂ) / M) := by
    simp only [dotProduct, Pi.zero_apply, zero_add, Int.cast_mul, Int.cast_sum, Int.cast_ofNat, Finset.mul_sum,
      Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hA]
    push_cast
    field_simp
  rw [theta_multiset_coefficient, theta_exponential_summand, theta_series_lattice_term, matrix_of_coordinates, symmetric_quadratic_form_eq_sum, pow_zero, one_mul,
    Complex.exp_add, residue_character_component, ← Complex.exp_int_mul]
  rw [h1, h2]
  ring

private theorem summable_weighted_theta_1 (hM : 0 < M) (s : Multiset (Fin g)) (c : Der_100 g M)
    (x : complex_coordinate_domain g) :
    HasSum (fun n => theta_multiset_coefficient s M c n * theta_exponential_summand M 0 (theta_quadratic_exponent M c n) x.1) ((polynomial_index_of_multiset s M c).1 x) ∧
      Summable fun n => ‖theta_multiset_coefficient s M c n * theta_exponential_summand M 0 (theta_quadratic_exponent M c n) x.1‖ := by
  have hs := summable_norm_theta_derivative s (τ := matrix_of_coordinates x.1) x.2 (fun j => ((c.1 j : ℕ) : ℝ) / M)
    (fun j => (0 : Fin g → ℂ) j + ((c.2 j : ℕ) : ℂ) / M)
  simp only [theta_summand_expansion hM]
  exact ⟨hs.of_norm.hasSum, hs⟩

private theorem residue_character_zpow_mod (hM : 0 < M) (e : ℤ) :
    residue_character_component M ^ e = residue_character_component M ^ (e % (8 * M ^ 2 : ℕ)).toNat := by
  have h1 : residue_character_component M ^ (8 * M ^ 2) = 1 := by
    have hM' : (M : ℂ) ≠ 0 := by exact_mod_cast hM.ne'
    rw [residue_character_component, ← Complex.exp_nat_mul]
    have h : ((8 * M ^ 2 : ℕ) : ℂ) * (2 * Real.pi * I / (8 * M ^ 2)) = 2 * Real.pi * I := by
      push_cast
      field_simp
    rw [h, Complex.exp_two_pi_mul_I]
  have h0 : residue_character_component M ≠ 0 := Complex.exp_ne_zero _
  have hN : ((8 * M ^ 2 : ℕ) : ℤ) ≠ 0 := by positivity
  have hk : (((e % (8 * M ^ 2 : ℕ)).toNat : ℕ) : ℤ) = e % (8 * M ^ 2 : ℕ) :=
    Int.toNat_of_nonneg (Int.emod_nonneg _ hN)
  conv_lhs => rw [← Int.emod_add_mul_ediv e (8 * M ^ 2 : ℕ)]
  rw [zpow_add₀ h0, _root_.zpow_mul, zpow_natCast, h1, _root_.one_zpow, mul_one]
  conv_lhs => rw [← hk, zpow_natCast]

private theorem eq_of_sq_eq_of_sign_eq {s s' : ℤ} (h : s * s = s' * s') (hs : 0 ≤ s ↔ 0 ≤ s') : s = s' := by
  rcases mul_self_eq_mul_self_iff.1 h with h | h
  · exact h
  · rcases le_or_gt 0 s with h0 | h0
    · have := hs.1 h0
      omega
    · have h1 : s' < 0 := by
        by_contra h1
        exact absurd (hs.2 (not_lt.1 h1)) (not_le.2 h0)
      omega

private theorem theta_exponent_fiber_card_le (hM : 0 < M) (c : Der_100 g M) (S : Finset (Fin g → ℤ))
    (m : upper_triangular_indices g → ℤ) : (S.filter fun n => theta_quadratic_exponent M c n = m).card ≤ 2 ^ g := by
  classical
  have h := Finset.card_le_card_of_injOn (fun n (j : Fin g) => decide (0 ≤ derivation_lattice_coordinate M c n j))
    (s := S.filter fun n => theta_quadratic_exponent M c n = m) (t := Finset.univ)
    (fun _ _ => Finset.mem_coe.2 (Finset.mem_univ _)) ?_
  · simpa using h
  · intro n hn n' hn' hsg
    have h1 := (Finset.mem_filter.1 (Finset.mem_coe.1 hn)).2
    have h2 := (Finset.mem_filter.1 (Finset.mem_coe.1 hn')).2
    funext j
    have hsq : derivation_lattice_coordinate M c n j * derivation_lattice_coordinate M c n j = derivation_lattice_coordinate M c n' j * derivation_lattice_coordinate M c n' j := by
      rw [← theta_exponent_diagonal, ← theta_exponent_diagonal, h1, h2]
    have hs := congrFun hsg j
    simp only [decide_eq_decide] at hs
    have hs' := eq_of_sq_eq_of_sign_eq hsq hs
    simp only [derivation_lattice_coordinate] at hs'
    have hM' : (M : ℤ) ≠ 0 := by exact_mod_cast hM.ne'
    exact mul_left_cancel₀ hM' (by linarith)

private theorem theta_coefficient_growth_bound (hM : 0 < M) (c : Der_100 g M) {d K E : ℕ} {F : polynomial_index_space_1 g}
    (a : (Fin g → ℤ) → ℂ) (w e : (Fin g → ℤ) → ℤ) (ha : ∀ n, a n = (w n : ℂ) * residue_character_component M ^ e n)
    (hw : ∀ n, |w n| ≤ K * ((triangular_index_weight_1 (theta_quadratic_exponent M c n)).toNat + 1) ^ E)
    (hF : ∀ x : complex_coordinate_domain g, HasSum (fun n => a n * theta_exponential_summand M d (theta_quadratic_exponent M c n) x.1) (F.1 x) ∧
      Summable fun n => ‖a n * theta_exponential_summand M d (theta_quadratic_exponent M c n) x.1‖)
    (hd : period_degree_condition d F) : polynomial_matrix_bounds M d (2 ^ g * K) E F := by
  classical
  have hm := theta_exponent_triangular_1 M c
  have hfin : ∀ D B : ℕ, {n | (fun _ => d) n ≤ D ∧ triangular_index_weight_1 (theta_quadratic_exponent M c n) ≤ B}.Finite :=
    fun D B => (finite_theta_weight_sublevel hM c B).subset fun n hn => hn.2
  refine ⟨⟨Fin g → ℤ, fun _ => d, theta_quadratic_exponent M c, a, fun _ => trivial, hm, hfin, hF⟩, hd, fun m => ?_⟩
  rw [period_series_of_locally_finite_weights (d := fun _ => d) hM hm hfin hF]
  set S := (finite_theta_weight_sublevel hM c (triangular_index_weight_1 m).toNat).toFinset.filter
    (fun n => theta_quadratic_exponent M c n = m) with hS
  have hsum : (∑' n, if d = d ∧ theta_quadratic_exponent M c n = m then a n else 0) = ∑ n ∈ S, a n := by
    rw [tsum_eq_sum (s := S) ?_]
    · refine Finset.sum_congr rfl fun n hn => ?_
      rw [ite_eq_left_iff]
      exact fun h => absurd ⟨rfl, (Finset.mem_filter.1 hn).2⟩ h
    · intro n hn
      rw [ite_eq_right_iff]
      rintro ⟨-, h⟩
      refine absurd ?_ hn
      refine Finset.mem_filter.2 ⟨(Set.Finite.mem_toFinset _).2 ?_, h⟩
      show triangular_index_weight_1 (theta_quadratic_exponent M c n) ≤ _
      rw [h]
      exact Int.self_le_toNat _
  have hr : ∀ n, (e n % (8 * M ^ 2 : ℕ)).toNat < 8 * M ^ 2 := by
    intro n
    have hpos : 0 < 8 * M ^ 2 := by positivity
    generalize 8 * M ^ 2 = N at hpos ⊢
    have h0 : (0 : ℤ) < N := by exact_mod_cast hpos
    have := Int.emod_lt_of_pos (e n) h0
    have := Int.emod_nonneg (e n) h0.ne'
    omega
  let r : (Fin g → ℤ) → Fin (8 * M ^ 2) := fun n => ⟨(e n % (8 * M ^ 2 : ℕ)).toNat, hr n⟩
  refine ⟨fun j => ∑ n ∈ S with r n = j, w n, ?_, ?_⟩
  · rw [hsum]
    have hj : ∀ j : Fin (8 * M ^ 2), ((∑ n ∈ S with r n = j, w n : ℤ) : ℂ) * residue_character_component M ^ (j : ℕ) =
        ∑ n ∈ S with r n = j, (w n : ℂ) * residue_character_component M ^ (r n : ℕ) := by
      intro j
      rw [Int.cast_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun n hn => ?_
      rw [(Finset.mem_filter.1 hn).2]
    rw [Finset.sum_congr rfl fun j _ => hj j, Finset.sum_fiberwise]
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [ha, residue_character_zpow_mod hM]
  · have hcard := theta_exponent_fiber_card_le hM c
      (finite_theta_weight_sublevel hM c (triangular_index_weight_1 m).toNat).toFinset m
    rw [← hS] at hcard
    calc ∑ j, |∑ n ∈ S with r n = j, w n| ≤ ∑ j, ∑ n ∈ S with r n = j, |w n| :=
          Finset.sum_le_sum fun j _ => Finset.abs_sum_le_sum_abs _ _
      _ = ∑ n ∈ S, |w n| := Finset.sum_fiberwise S r _
      _ ≤ ∑ n ∈ S, (K * ((triangular_index_weight_1 m).toNat + 1) ^ E : ℤ) := Finset.sum_le_sum fun n hn => by
          have h := hw n
          rwa [(Finset.mem_filter.1 hn).2] at h
      _ = S.card * (K * ((triangular_index_weight_1 m).toNat + 1) ^ E : ℤ) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ 2 ^ g * (K * ((triangular_index_weight_1 m).toNat + 1) ^ E : ℤ) := by
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          exact_mod_cast hcard
      _ = _ := by push_cast; ring

private theorem abs_lattice_coordinate_le (c : Der_100 g M) (n : Fin g → ℤ) (j : Fin g) :
    |derivation_lattice_coordinate M c n j| ≤ ((triangular_index_weight_1 (theta_quadratic_exponent M c n)).toNat : ℤ) + 1 := by
  have h1 := coordinate_square_le_theta_weight M c n j
  have h2 := Int.self_le_toNat (triangular_index_weight_1 (theta_quadratic_exponent M c n))
  have h3 : |derivation_lattice_coordinate M c n j| ≤ derivation_lattice_coordinate M c n j * derivation_lattice_coordinate M c n j := by
    rw [← abs_mul_abs_self]
    rcases (abs_nonneg (derivation_lattice_coordinate M c n j)).eq_or_lt with h | h
    · rw [← h]
      simp
    · nlinarith
  linarith

private theorem scaled_singleton_polynomial_bounds (hM : 0 < M) (c : Der_100 g M) (j : Fin g) :
    polynomial_matrix_bounds M 0 (2 ^ g * 1) 1 ((M : ℂ) • polynomial_index_of_multiset {j} M c) := by
  refine theta_coefficient_growth_bound hM c (fun n => (M : ℂ) * theta_multiset_coefficient {j} M c n) (fun n => derivation_lattice_coordinate M c n j)
    (fun n => 8 * ∑ i, derivation_lattice_coordinate M c n i * ((c.2 i : ℕ) : ℤ)) (fun n => ?_) (fun n => ?_) (fun x => ?_) ?_
  · simp only [theta_multiset_coefficient, weighted_degree_1, Multiset.map_singleton, Multiset.prod_singleton]
    rw [cast_lattice_coordinate hM]
    ring
  · simpa using abs_lattice_coordinate_le c n j
  · obtain ⟨h1, h2⟩ := summable_weighted_theta_1 hM {j} c x
    have wed_100 : ((M : ℂ) • polynomial_index_of_multiset {j} M c).1 x = M * (polynomial_index_of_multiset {j} M c).1 x := rfl
    refine ⟨?_, ?_⟩
    · rw [wed_100]
      simpa only [mul_assoc] using h1.mul_left (M : ℂ)
    · simpa only [mul_assoc, norm_mul] using h2.mul_left ‖(M : ℂ)‖
  · refine ⟨fun τ => (M : ℂ) * theta_partial_derivative {j} M τ 0 c, fun x => ?_⟩
    rw [pow_zero, one_mul]
    rfl

theorem theta_constant_polynomial_bounds (hM : 0 < M) (c : Der_100 g M) : polynomial_matrix_bounds M 1 (2 ^ g) 0 (theta_constant M c) := by
  have h := theta_coefficient_growth_bound (d := 1) (K := 1) (E := 0) (F := theta_constant M c) hM c (theta_multiset_coefficient 0 M c)
    (fun _ => 1) (fun n => 8 * ∑ j, derivation_lattice_coordinate M c n j * ((c.2 j : ℕ) : ℤ))
    (fun n => by simp [theta_multiset_coefficient, weighted_degree_1]) (fun n => by simp) (fun x => ?_)
    (theta_constant_period_degree M c)
  · simpa using h
  · obtain ⟨h1, h2⟩ := summable_weighted_theta_1 hM 0 c x
    have wed_100 : (theta_constant M c).1 x = x.1 none * (polynomial_index_of_multiset 0 M c).1 x := rfl
    have ht : ∀ n, theta_multiset_coefficient 0 M c n * theta_exponential_summand M 1 (theta_quadratic_exponent M c n) x.1 =
        x.1 none * (theta_multiset_coefficient 0 M c n * theta_exponential_summand M 0 (theta_quadratic_exponent M c n) x.1) := fun n => by
      simp only [theta_exponential_summand, pow_one, pow_zero]
      ring
    refine ⟨?_, (h2.mul_left ‖x.1 none‖).congr fun n => by rw [ht]; exact (norm_mul _ _).symm⟩
    rw [wed_100]
    convert h1.mul_left (x.1 none) using 1
    funext n
    exact ht n

theorem scaled_rank_polynomial_bounds (hM : 0 < M) (E : Fin g → Der_100 g M) :
    polynomial_matrix_bounds M (g + 2) (genus_degree_cutoff g) (bombieri_dimension_constant g) (((M : ℂ) ^ g) • rank_index_polynomial M E) := by
  classical
  set A : Matrix (Fin g) (Fin g) (polynomial_index_space_1 g) := Matrix.of fun i j => polynomial_index_of_multiset {j} M (E i) with hA
  have heq : ((M : ℂ) ^ g) • rank_index_polynomial M E = distinguished_polynomial_index g ^ (g + 2) * ((M : ℂ) • A).det := by
    rw [Matrix.det_smul_of_tower, Fintype.card_fin, mul_smul_comm]
    rfl
  have dif_105 : polynomial_matrix_bounds M 0 (g.factorial * (2 ^ lattice_pair_comparison g * (2 ^ g * 1)) ^ g) (g * (1 + lattice_pair_comparison g))
      ((M : ℂ) • A).det := by
    rw [Matrix.det_apply]
    have h := polynomial_matrix_bounds_sum (M := M) (s := (Finset.univ : Finset (Equiv.Perm (Fin g)))) (d := 0)
      (E := g * (1 + lattice_pair_comparison g)) (H := fun _ => (2 ^ lattice_pair_comparison g * (2 ^ g * 1)) ^ g)
      (F := fun σ => Equiv.Perm.sign σ • ∏ i, ((M : ℂ) • A) (σ i) i) (hF := fun σ _ => ?_)
    · simpa [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin] using h
    · have hp := finite_theta_sum_bound hM (Finset.univ : Finset (Fin g)) (fun _ => 0) (fun _ => 2 ^ g * 1) (fun _ => 1)
        (fun i => ((M : ℂ) • A) (σ i) i) fun i _ => scaled_singleton_polynomial_bounds hM (E (σ i)) i
      simp only [Finset.sum_const_zero, Finset.prod_const, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        smul_eq_mul, upper_triangular_index_cardinality] at hp
      have hz := hp.point_condition_zsmul (Equiv.Perm.sign σ : ℤ)
      rw [Int.units_natAbs, one_mul, Int.cast_smul_eq_zsmul, ← Units.smul_def] at hz
      exact hz
  have height_bound_prod := ((distinguished_index_polynomial_bounds (g := g) hM).pow hM (g + 2)).mul hM dif_105
  rw [upper_triangular_index_cardinality] at height_bound_prod
  have hd : 1 * (g + 2) + 0 = g + 2 := by ring
  rw [hd] at height_bound_prod
  rw [heq]
  refine height_bound_prod.mono ?_ ?_
  · rw [genus_degree_cutoff]
    have h1 : 2 ^ lattice_pair_comparison g * (2 ^ lattice_pair_comparison g * 1) ^ (g + 2) * (g.factorial * (2 ^ lattice_pair_comparison g * (2 ^ g * 1)) ^ g) =
        g.factorial * 2 ^ (lattice_pair_comparison g + lattice_pair_comparison g * (g + 2) + (lattice_pair_comparison g + g) * g) := by
      ring
    rw [h1]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by norm_num) (by nlinarith [Nat.zero_le (g * g)]))
  · rw [bombieri_dimension_constant]
    nlinarith [Nat.zero_le (g * lattice_pair_comparison g)]

end w_arith.AbelianHeights_1.RankOneRootRelations
