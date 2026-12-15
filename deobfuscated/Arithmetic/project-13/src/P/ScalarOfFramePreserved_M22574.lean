import P.SharpPairingEstimates_M18619

section

open MeasureTheory
open scoped BigOperators
noncomputable section
namespace w_arith.AllDegreesForm_1.NumberFieldPrimeSets.Bounded_1
open Ari_102 MetricCone

namespace positive_step_sum_bound

private theorem integral_indicator_mul_eq_min {c c' : ℝ} (hc : 0 ≤ c) (hc' : 0 ≤ c') :
    ∫ t, (Set.Ioc 0 c).indicator (1 : ℝ → ℝ) t * (Set.Ioc 0 c').indicator 1 t = min c c' := by
  have h : (fun t => (Set.Ioc 0 c).indicator (1 : ℝ → ℝ) t * (Set.Ioc 0 c').indicator 1 t) =
      (Set.Ioc 0 c ∩ Set.Ioc 0 c').indicator 1 := by
    rw [Set.inter_indicator_one]; rfl
  rw [h, integral_indicator_one (measurableSet_Ioc.inter measurableSet_Ioc), Set.Ioc_inter_Ioc,
      measureReal_def,
    Real.volume_Ioc, max_self, sub_zero, ENNReal.toReal_ofReal (le_min hc hc')]

private theorem integral_indicator_product (c c' : ℝ) :
    Integrable fun t => (Set.Ioc 0 c).indicator (1 : ℝ → ℝ) t * (Set.Ioc 0 c').indicator 1 t := by
  have h : (fun t => (Set.Ioc 0 c).indicator (1 : ℝ → ℝ) t * (Set.Ioc 0 c').indicator 1 t) =
      (Set.Ioc 0 c ∩ Set.Ioc 0 c').indicator 1 := by
    rw [Set.inter_indicator_one]; rfl
  rw [h, integrable_indicator_iff (measurableSet_Ioc.inter measurableSet_Ioc)]
  exact integrableOn_const (by rw [Set.Ioc_inter_Ioc, Real.volume_Ioc]; exact ENNReal.ofReal_ne_top)

private theorem min_quadratic_form_nonneg {α : Type*} (s : Finset α) (u c : α → ℝ) (hc : ∀ k, 0 ≤ c k) :
    0 ≤ ∑ k ∈ s, ∑ l ∈ s, u k * u l * min (c k) (c l) := by
  let f : α → ℝ → ℝ := fun k => (Set.Ioc 0 (c k)).indicator 1
  calc (0 : ℝ) ≤ ∫ t, (∑ k ∈ s, u k * f k t) * (∑ l ∈ s, u l * f l t) :=
        integral_nonneg fun t => mul_self_nonneg _
    _ = ∑ k ∈ s, ∑ l ∈ s, u k * u l * min (c k) (c l) := by
      simp_rw [Finset.sum_mul_sum]
      rw [integral_finsetSum _ fun k _ => integrable_finsetSum _ fun l _ =>
        ((integral_indicator_product (c k) (c l)).const_mul (u k * u l)).congr
            (Filter.Eventually.of_forall fun t => by
          simp only [f]; ring)]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [integral_finsetSum _ fun l _ =>
        ((integral_indicator_product (c k) (c l)).const_mul (u k * u l)).congr
            (Filter.Eventually.of_forall fun t => by
          simp only [f]; ring)]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [← integral_indicator_mul_eq_min (hc k) (hc l), ← integral_const_mul]
      congr 1; ext t; simp only [f]; ring

private theorem min_kernel_auxiliary_inequality (a b : ℕ → ℝ) (n m : ℕ) (ha : ∀ j, a j ≤ 1) (hb : ∀ i, b i ≤ 1)
    (t : ℝ) :
    let u : Option (ℕ ⊕ ℕ) → ℝ := fun k =>
        k.elim (-(∑ j ∈ Finset.range n, a j + t * ∑ i ∈ Finset.range m, b i))
      (Sum.elim (fun _ => 1) fun _ => t)
    let c : Option (ℕ ⊕ ℕ) → ℝ := fun k => k.elim 1 (Sum.elim a b)
    ∑ k ∈ ((Finset.range n).disjSum (Finset.range m)).insertNone,
      ∑ l ∈ ((Finset.range n).disjSum (Finset.range m)).insertNone, u k * u l * min (c k) (c l) =
    (∑ j ∈ Finset.range n, ∑ j' ∈ Finset.range n,
        min (a j) (a j') - (∑ j ∈ Finset.range n, a j) ^ 2) +
      2 * t * (∑ j ∈ Finset.range n, ∑ i ∈ Finset.range m, min (a j) (b i) -
        (∑ j ∈ Finset.range n, a j) * ∑ i ∈ Finset.range m, b i) +
      t ^ 2 * (∑ i ∈ Finset.range m, ∑ i' ∈ Finset.range m,
          min (b i) (b i') - (∑ i ∈ Finset.range m, b i) ^ 2) := by
  intro u c
  have ha' : ∀ j, min 1 (a j) = a j := fun j => min_eq_right (ha j)
  have ha'' : ∀ j, min (a j) 1 = a j := fun j => min_eq_left (ha j)
  have hb' : ∀ j, min 1 (b j) = b j := fun j => min_eq_right (hb j)
  have h_loc_13971 : ∀ j, min (b j) 1 = b j := fun j => min_eq_left (hb j)
  have comm : ∑ i ∈ Finset.range m, ∑ j ∈ Finset.range n, min (b i) (a j) =
      ∑ j ∈ Finset.range n, ∑ i ∈ Finset.range m, min (a j) (b i) := by
    rw [Finset.sum_comm]; simp_rw [min_comm]
  simp only [Finset.sum_insertNone, Finset.sum_disjSum, u, c, Option.elim, Sum.elim_inl,
      Sum.elim_inr, ha', ha'', hb',
    h_loc_13971, min_self, mul_one, one_mul]
  simp only [← Finset.mul_sum, Finset.sum_add_distrib, comm]
  ring

private theorem min_kernel_cauchy_schwarz (a b : ℕ → ℝ) (n m : ℕ) (ha0 : ∀ j, 0 ≤ a j) (ha : ∀ j, a j ≤ 1)
    (analytic_polynomial_condition_of_special_linear : ∀ i, 0 ≤ b i)
    (hb : ∀ i, b i ≤ 1) {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hvx : x ^ 2 = ∑ j ∈ Finset.range n, ∑ j' ∈ Finset.range n,
        min (a j) (a j') - (∑ j ∈ Finset.range n, a j) ^ 2)
    (hvy : y ^ 2 = ∑ i ∈ Finset.range m, ∑ i' ∈ Finset.range m,
        min (b i) (b i') - (∑ i ∈ Finset.range m, b i) ^ 2) :
    ∑ j ∈ Finset.range n, ∑ i ∈ Finset.range m, min (a j) (b i) -
      (∑ j ∈ Finset.range n, a j) * ∑ i ∈ Finset.range m, b i ≤ x * y := by
  set C := ∑ j ∈ Finset.range n, ∑ i ∈ Finset.range m, min (a j) (b i) -
      (∑ j ∈ Finset.range n, a j) * ∑ i ∈ Finset.range m, b i
  have exists_hermitian_quadratic_potential : ∀ t : ℝ, 0 ≤ y ^ 2 * (t * t) + 2 * C * t + x ^ 2 := fun t => by
    have h := min_quadratic_form_nonneg ((Finset.range n).disjSum (Finset.range m)).insertNone
      (fun k => k.elim (-(∑ j ∈ Finset.range n, a j + t * ∑ i ∈ Finset.range m, b i))
        (Sum.elim (fun _ => 1) fun _ => t)) (fun k => k.elim 1 (Sum.elim a b))
      (fun k => by rcases k with _ | k | k <;> simp [ha0, analytic_polynomial_condition_of_special_linear])
    rw [min_kernel_auxiliary_inequality a b n m ha hb t, ← hvx, ← hvy] at h
    linarith
  have d := discrim_le_zero exists_hermitian_quadratic_potential
  rw [discrim] at d
  nlinarith [mul_nonneg hx hy]

private theorem sum_min_eq_weighted_sum {a : ℕ → ℝ} (ha : Monotone a) (n : ℕ) :
    ∑ j ∈ Finset.range n, ∑ j' ∈ Finset.range n, min (a j) (a j') =
      ∑ j ∈ Finset.range n, (2 * ((n : ℝ) - j) - 1) * a j := by
  induction n with
  | zero => simp
  | succ n ih =>
    have left : ∑ j ∈ Finset.range n, min (a j) (a n) = ∑ j ∈ Finset.range n, a j :=
      Finset.sum_congr rfl fun j hj => min_eq_left (ha (Finset.mem_range.1 hj).le)
    have right : ∑ j ∈ Finset.range n, min (a n) (a j) = ∑ j ∈ Finset.range n, a j :=
      Finset.sum_congr rfl fun j hj => min_eq_right (ha (Finset.mem_range.1 hj).le)
    have shift : ∑ j ∈ Finset.range n, (2 * (((n + 1 : ℕ) : ℝ) - j) - 1) * a j =
        ∑ j ∈ Finset.range n, (2 * ((n : ℝ) - j) - 1) * a j + 2 * ∑ j ∈ Finset.range n, a j := by
      rw [Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      push_cast
      ring
    simp only [Finset.sum_range_succ, Finset.sum_add_distrib, left, right, ih, min_self, shift]
    push_cast
    ring

private theorem max_sub_zero_eq_sub_min (p q : ℝ) : max (p - q) 0 = p - min p q := by
  rcases le_total p q with h | h
  · rw [max_eq_right (sub_nonpos.2 h), min_eq_left h, sub_self]
  · rw [max_eq_left (sub_nonneg.2 h), min_eq_right h]

variable {A : MaskedCoefficientBounds}

private theorem step_rank_mem_unit_interval (y : A.M.F) (s : ℝ) : 0 ≤ Fin_101.eta_100 (y.step s) ∧
    Fin_101.eta_100 (y.step s) ≤ 1 := by
  refine ⟨ENNReal.toReal_nonneg, (Fin_101.subspace_measure_strict_mono.monotone le_top).trans_eq ?_⟩
  rw [Fin_101.rank_top_eq_card, A.paired_integrals_eq_diagonal]
  simp

private theorem step_measure_bound_1 (y : A.M.F) (R : ℕ) : Monotone fun j : ℕ =>
    Fin_101.eta_100 (y.step ((R : ℝ) - j)) :=
  fun _ _ h => Fin_101.subspace_measure_strict_mono.monotone (y.anti (by gcongr))

private theorem filtration_step_measure_difference {y : A.M.F} {R : ℕ} (hy : weighted_atlas_transform.is_bounded_integral_filtration y R) :
    isi_100 y.exists_maximal_ideal_of_valuation ^ 2 = ∑ j ∈ Finset.range (2 * R), ∑ j' ∈ Finset.range (2 * R),
            min (Fin_101.eta_100 (y.step ((R : ℝ) - j))) (Fin_101.eta_100 (y.step ((R : ℝ) - j'))) -
      (∑ j ∈ Finset.range (2 * R), Fin_101.eta_100 (y.step ((R : ℝ) - j))) ^ 2 := by
  have mean := hy.projection_coloring_eq
  have norm := hy.norm_sq_eq_step_sum
  rw [A.paired_integrals_eq_diagonal] at mean norm
  have coeff : ∑ j ∈ Finset.range (2 * R),
      (2 * (((2 * R : ℕ) : ℝ) - j) - 1) * Fin_101.eta_100 (y.step ((R : ℝ) - j)) =
      ∑ j ∈ Finset.range (2 * R), (2 * ((R : ℝ) - j) - 1) * Fin_101.eta_100 (y.step ((R : ℝ) - j)) +
        2 * R * ∑ j ∈ Finset.range (2 * R), Fin_101.eta_100 (y.step ((R : ℝ) - j)) := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    push_cast
    ring
  rw [Mri_100.centered_norm_sq (show Ari_102.paired_integrals_eq_diagonal (A.M.Sub Unit) = 1 from A.paired_integrals_eq_diagonal),
      sum_min_eq_weighted_sum (step_measure_bound_1 y R),
    coeff, ← mean, norm]
  ring

end positive_step_sum_bound

open positive_step_sum_bound in
theorem le_sum_positive_step_differences : positive_step_sum_bound := by
  intro A y z R' R hy hz
  have my := hy.projection_coloring_eq
  have prime_ideal_matrix_lift := hz.projection_coloring_eq
  rw [A.paired_integrals_eq_diagonal, mul_one] at my prime_ideal_matrix_lift
  have local_orbit_comparison := min_kernel_cauchy_schwarz (fun j => Fin_101.eta_100 (y.step ((R' : ℝ) - j)))
      (fun i => Fin_101.eta_100 (z.step ((R : ℝ) - i)))
    (2 * R') (2 * R) (fun j => (step_rank_mem_unit_interval y _).1) (fun j => (step_rank_mem_unit_interval y _).2)
        (fun i => (step_rank_mem_unit_interval z _).1)
    (fun i => (step_rank_mem_unit_interval z _).2) (matrix_norm_nonneg y.exists_maximal_ideal_of_valuation) (matrix_norm_nonneg z.exists_maximal_ideal_of_valuation) (filtration_step_measure_difference hy)
        (filtration_step_measure_difference hz)
  simp only [max_sub_zero_eq_sub_min, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_range,
      nsmul_eq_mul]
  rw [← my, ← prime_ideal_matrix_lift] at local_orbit_comparison
  rw [← Finset.mul_sum, ← my]
  push_cast
  linarith [local_orbit_comparison]

end w_arith.AllDegreesForm_1.NumberFieldPrimeSets.Bounded_1

end

end

section

open scoped ENNReal BigOperators
noncomputable section
namespace w_arith.AllDegreesForm_1.NumberFieldPrimeSets.Bounded_1
open Ari_102 NumberField

private abbrev scalar_of_frame_preserved {R : Type} (c : R) : Matrix Unit Unit R := Matrix.of fun _ _ => c

private theorem singleton_matrix_mul_2 {R : Type} [CommRing R] (a b : R) : scalar_of_frame_preserved (a * b) =
    scalar_of_frame_preserved a * scalar_of_frame_preserved b := by
  ext i j
  simp [Matrix.mul_apply]

private theorem frame_scalar_add {R : Type} [CommRing R] (a b : R) : scalar_of_frame_preserved (a + b) =
    scalar_of_frame_preserved a + scalar_of_frame_preserved b := by
  ext i j
  simp

private theorem prime_operator_mono (A : MaskedCoefficientBounds) (ℓ : Nat.Primes) {ι κ : Type} [Fintype ι] [Fintype κ]
    (t : Matrix κ ι A.Pol_101)
    {S S' : (A.exi_101 ℓ).T.toint_102.Sub ι} (h : S ≤ S') : A.B.op ℓ t S ≤ A.B.op ℓ t S' := by
  rw [← sup_eq_right.2 h, A.B.op_sup]
  exact le_sup_left

private theorem masked_prime_bound (A : MaskedCoefficientBounds) (ℓ : Nat.Primes) (c : A.Pol_101) (U : A.M.Sub Unit) :
    A.B.op ℓ (scalar_of_frame_preserved c) (A.B.disjoint_average_norm_dist_bounds ℓ U) ≤ A.B.disjoint_average_norm_dist_bounds ℓ U := by
  refine (A.B.matrix_bound ℓ _ U).trans ((A.B.disjoint_average_norm_dist_bounds ℓ).mono ?_)
  have e : integer_matrix_to_field (scalar_of_frame_preserved c) = ((c : A.F)) • (1 : Matrix Unit Unit A.F) := by
    ext i j
    simp
  rw [e]
  exact (int_102.Sub.map_smul_le _ _ U).trans (int_102.Sub.map_one_1 U).le

private theorem average_distance_top (A : MaskedCoefficientBounds) (ℓ : Nat.Primes) : A.B.disjoint_average_norm_dist_bounds ℓ (⊤ : A.M.Sub Unit) =
    (A.exi_101 ℓ).T.o := by
  rw [A.B.pointwise_eq]
  exact (A.exi_101 ℓ).image_top_eq_power

private theorem average_distance_le_annihilator_bound (A : MaskedCoefficientBounds) (ℓ : Nat.Primes) (U : A.M.Sub Unit) : A.B.disjoint_average_norm_dist_bounds ℓ U ≤
    (A.exi_101 ℓ).T.o := by
  rw [← average_distance_top A ℓ]
  exact (A.B.disjoint_average_norm_dist_bounds ℓ).mono le_top

private theorem map_pow_le_pow_2 (A : MaskedCoefficientBounds) (ℓ : Nat.Primes) (c : A.Pol_101) :
    A.B.op ℓ (scalar_of_frame_preserved c) (A.exi_101 ℓ).T.o ≤ (A.exi_101 ℓ).T.o := by
  rw [← average_distance_top A ℓ]
  exact masked_prime_bound A ℓ c ⊤

private theorem invariant_subspace_image (A : MaskedCoefficientBounds) (ℓ : Nat.Primes) (m : ℕ) (hm : ¬ (ℓ : ℕ) ∣ m)
    (U : A.M.Sub Unit) :
    A.B.op ℓ (scalar_of_frame_preserved (m : A.Pol_101)) (A.B.disjoint_average_norm_dist_bounds ℓ U) = A.B.disjoint_average_norm_dist_bounds ℓ U := by
  have e : scalar_of_frame_preserved (m : A.Pol_101) = cast_int_matrix A.Pol_101 ((m : ℤ) • (1 : Matrix Unit Unit ℤ)) := by
    ext ⟨⟩ ⟨⟩
    simp [Matrix.natCast_apply]
  have hC : A.B.disjoint_average_norm_dist_bounds ℓ U ∈ (A.exi_101 ℓ).T.C Unit := (A.B.prime_congruence_1 ℓ U).1.1
  have hm0 : (m : ℤ) ≠ 0 := by
    rintro h
    exact hm (by rw [Int.natCast_eq_zero.1 h]; exact dvd_zero _)
  have wed_100 : padicValInt ℓ (m : ℤ) = 0 := by
    refine padicValInt.eq_zero_of_not_dvd ?_
    exact_mod_cast hm
  rw [e, A.B.matrix_identity_at_prime, A.B.exists_monic_annihilator_of_commute ℓ _ hC _ hm0, wed_100, Nat.cast_zero]
  exact Closed_1.zero_stage_eq_self hC

private theorem scalar_operator_bound (A : MaskedCoefficientBounds) (ℓ : Nat.Primes) (c : A.Pol_101) {S : (A.exi_101 ℓ).T.toint_102.Sub Unit}
    (h : S ≤ (A.exi_101 ℓ).T.o) : A.B.op ℓ (scalar_of_frame_preserved c) S ≤ A.B.op ℓ (scalar_of_frame_preserved c) (A.exi_101 ℓ).T.o :=
  prime_operator_mono A ℓ _ h

private theorem masked_operator_comparison (A : MaskedCoefficientBounds) (ℓ : Nat.Primes) (α β : A.Pol_101) (hαβ : congruent_mod_nat ℓ α β)
    (Y Z : (A.exi_101 ℓ).T.toint_102.Sub Unit) (hY : A.B.op ℓ (scalar_of_frame_preserved α) (A.exi_101 ℓ).T.o ≤ Y)
    (int_109 : A.B.op ℓ (scalar_of_frame_preserved β) (A.exi_101 ℓ).T.o ≤ Z) (U : A.M.Sub Unit) :
    A.B.disjoint_average_norm_dist_bounds ℓ U ≤ (A.B.disjoint_average_norm_dist_bounds ℓ U ⊓ Y) ⊔ (A.B.disjoint_average_norm_dist_bounds ℓ U ⊓ Z) := by
  obtain ⟨x, y, m, hm, hxy⟩ := hαβ
  have part : ∀ (c d : A.Pol_101) (W : (A.exi_101 ℓ).T.toint_102.Sub Unit), A.B.op ℓ (scalar_of_frame_preserved c) (A.exi_101 ℓ).T.o ≤ W →
      A.B.op ℓ (scalar_of_frame_preserved (d * c)) (A.B.disjoint_average_norm_dist_bounds ℓ U) ≤ A.B.disjoint_average_norm_dist_bounds ℓ U ⊓ W := by
    intro c d W hW
    refine le_inf (masked_prime_bound A ℓ _ U) ?_
    rw [mul_comm, singleton_matrix_mul_2, A.B.op_mul]
    exact (scalar_operator_bound A ℓ c ((masked_prime_bound A ℓ d U).trans (average_distance_le_annihilator_bound A ℓ U))).trans hW
  calc A.B.disjoint_average_norm_dist_bounds ℓ U = A.B.op ℓ (scalar_of_frame_preserved (m : A.Pol_101)) (A.B.disjoint_average_norm_dist_bounds ℓ U) := (invariant_subspace_image A ℓ m hm U).symm
    _ = A.B.op ℓ (scalar_of_frame_preserved (x * α) + scalar_of_frame_preserved (y * β)) (A.B.disjoint_average_norm_dist_bounds ℓ U) := by rw [← frame_scalar_add, hxy]
    _ ≤ _ := (A.B.op_add ℓ _ _ _).trans (sup_le_sup (part α x Y hY) (part β y Z int_109))

private theorem masked_operator_dominance (A : MaskedCoefficientBounds) (ℓ : Nat.Primes) (α β : A.Pol_101) (hαβ : congruent_mod_nat ℓ α β)
    (Y Z : (A.exi_101 ℓ).T.toint_102.Sub Unit) (hY : A.B.op ℓ (scalar_of_frame_preserved α) (A.exi_101 ℓ).T.o ≤ Y)
    (int_109 : A.B.op ℓ (scalar_of_frame_preserved β) (A.exi_101 ℓ).T.o ≤ Z) (U : A.M.Sub Unit) :
    (A.exi_101 ℓ).T.rel (A.B.disjoint_average_norm_dist_bounds ℓ U) Y + (A.exi_101 ℓ).T.rel (A.B.disjoint_average_norm_dist_bounds ℓ U) Z =
      (A.exi_101 ℓ).T.rel (A.B.disjoint_average_norm_dist_bounds ℓ U) (Y ⊓ Z) := by
  have sym_101 := (A.exi_101 ℓ).T.rel_sup_add_rel_inf (A := A.B.disjoint_average_norm_dist_bounds ℓ U) (B := A.B.disjoint_average_norm_dist_bounds ℓ U)
      (a := A.B.disjoint_average_norm_dist_bounds ℓ U ⊓ Y)
    (b := A.B.disjoint_average_norm_dist_bounds ℓ U ⊓ Z) inf_le_left inf_le_left
  rw [(A.exi_101 ℓ).T.rel_inf_right, (A.exi_101 ℓ).T.rel_inf_right, sup_idem, inf_idem,
    (A.exi_101 ℓ).T.ree_100 (masked_operator_comparison A ℓ α β hαβ Y Z hY int_109 U), zero_add] at sym_101
  rw [sym_101, ← (A.exi_101 ℓ).T.rel_inf_right (A.B.disjoint_average_norm_dist_bounds ℓ U) (Y ⊓ Z)]
  congr 1
  rw [inf_inf_inf_comm, inf_idem]

private theorem congruent_mod_nat_mul {R : Type} [CommRing R] (ℓ : Nat.Primes) {a b c : R}
    (hb : congruent_mod_nat ℓ a b)
    (hc : congruent_mod_nat ℓ a c) : congruent_mod_nat ℓ a (b * c) := by
  obtain ⟨x, y, m, hm, h⟩ := hb
  obtain ⟨x', y', m', hm', h'⟩ := hc
  refine ⟨x * x' * a + x * y' * c + y * b * x', y * y', m * m', fun hd => ?_, ?_⟩
  · rcases (Nat.Prime.dvd_mul ℓ.2).1 hd with hd | hd
    exacts [hm hd, hm' hd]
  · push_cast
    rw [← h, ← h']
    ring

private theorem congruent_mod_nat_one {R : Type} [CommRing R] (ℓ : Nat.Primes) (a : R) : congruent_mod_nat ℓ a 1 :=
  ⟨0, 1, 1, ℓ.2.one_lt.ne' ∘ Nat.eq_one_of_dvd_one, by simp⟩

theorem ideal_factorization_condition_holds_1 : sum_rel_le_rel_of_pairwise_congruent := by
  intro A ℓ k a Y X U co_mul_vec_eq_map_of_real_mul_vec hY
  classical
  have main : ∀ s : Finset (Fin k), ∑ v ∈ s, (A.exi_101 ℓ).T.rel (A.B.disjoint_average_norm_dist_bounds ℓ U) (Y v) =
      (A.exi_101 ℓ).T.rel (A.B.disjoint_average_norm_dist_bounds ℓ U) (s.inf Y) ∧ A.B.op ℓ (scalar_of_frame_preserved (∏ v ∈ s, a v)) (A.exi_101 ℓ).T.o ≤
          s.inf Y := by
    intro s
    induction s using Finset.induction_on with
    | empty => exact ⟨by simp [(A.exi_101 ℓ).T.ree_100 le_top], le_top⟩
    | insert v s wed_100 ih =>
      have hcop : congruent_mod_nat ℓ (a v) (∏ w ∈ s, a w) :=
        Finset.prod_induction _ _ (fun _ _ => congruent_mod_nat_mul ℓ) (congruent_mod_nat_one ℓ _)
          fun w hw => co_mul_vec_eq_map_of_real_mul_vec (fun e => wed_100 (e ▸ hw))
      rw [Finset.sum_insert wed_100, Finset.inf_insert, Finset.prod_insert wed_100, ih.1]
      refine ⟨masked_operator_dominance A ℓ _ _ hcop _ _ (hY v).1 ih.2 U, le_inf ?_ ?_⟩
      · rw [singleton_matrix_mul_2, A.B.op_mul]
        exact (prime_operator_mono A ℓ _ (map_pow_le_pow_2 A ℓ _)).trans (hY v).1
      · rw [mul_comm, singleton_matrix_mul_2, A.B.op_mul]
        exact (prime_operator_mono A ℓ _ (map_pow_le_pow_2 A ℓ _)).trans ih.2
  rw [(main Finset.univ).1]
  exact (A.exi_101 ℓ).T.rel_antitone_right_1 _ (Finset.le_inf fun v _ => (hY v).2)

end w_arith.AllDegreesForm_1.NumberFieldPrimeSets.Bounded_1

end

end

noncomputable section
namespace w_arith.AllDegreesForm_1.NumberFieldPrimeSets.Bounded_1
open Ari_102

namespace exists_scaled_matrix_inverse

def rectangular_relation_matrix {R : Type} [CommRing R] (s Q : R) (e : ℕ) : Matrix (Fin e) (Fin (e + 1)) R :=
  fun i j => if (i : ℕ) < j then s ^ ((j : ℕ) - i - 1) * Q ^ (e - 1 - ((j : ℕ) - i - 1)) else 0

theorem linear_form_matrix_entry {R : Type} [CommRing R] {m e : ℕ} (r : Matrix (Fin m) (Fin (e + 1)) R)
    (α β : R) (i : Fin m) (k : Fin e) :
    (r * weighted_atlas_transform.linear_form_mul_matrix α β e) i k = r i k.succ * α + r i k.castSucc * β := by
  have h₁ : ∀ j : Fin (e + 1), ((j : ℕ) = k + 1) ↔ j = k.succ := fun j => by simp [Fin.ext_iff]
  have h₂ : ∀ j : Fin (e + 1), ((j : ℕ) = k) ↔ j = k.castSucc := fun j => by simp [Fin.ext_iff]
  simp only [Matrix.mul_apply, weighted_atlas_transform.linear_form_mul_matrix, mul_add, Finset.sum_add_distrib, mul_ite,
      mul_zero, h₁, h₂,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true]

end exists_scaled_matrix_inverse

open exists_scaled_matrix_inverse in
theorem exists_scaled_inverse : exists_scaled_matrix_inverse := by
  intro R _ s Q e
  refine ⟨rectangular_relation_matrix s Q e, ?_, ?_⟩
  · ext i k
    rw [linear_form_matrix_entry]
    simp only [rectangular_relation_matrix, Fin.val_succ, Fin.val_castSucc, Matrix.smul_apply, Matrix.one_apply,
      smul_eq_mul]
    rcases lt_trichotomy (i : ℕ) k with h | h | h
    · have eva_108 : i ≠ k := fun h' => by rw [h'] at h; exact lt_irrefl _ h
      obtain ⟨c, hc⟩ : ∃ c, (k : ℕ) = i + c + 1 := ⟨k - i - 1, by omega⟩
      have hk := k.isLt
      have h₁ : (k : ℕ) + 1 - i - 1 = c + 1 := by omega
      have h₂ : (k : ℕ) - i - 1 = c := by omega
      have h₃ : e - 1 - c = (e - 1 - (c + 1)) + 1 := by omega
      rw [ite_eq_left (by omega), ite_eq_left h, ite_eq_right eva_108, h₁, h₂, h₃]
      ring
    · have hik : i = k := Fin.ext h
      have hk := k.isLt
      have h₃ : e = (e - 1) + 1 := by omega
      rw [ite_eq_left (by omega), ite_eq_right (by omega), ite_eq_left hik]
      simp only [h, Nat.add_sub_cancel_left, Nat.sub_self, pow_zero, one_mul, Nat.sub_zero, mul_one]
      conv_rhs => rw [h₃]
      ring
    · have eva_108 : i ≠ k := fun h' => by rw [h'] at h; exact lt_irrefl _ h
      rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right eva_108]
      ring
  · intro i j
    by_cases h : (i : ℕ) < j
    · have hj := j.isLt
      exact Or.inr ⟨(j : ℕ) - i - 1, by omega, by simp only [rectangular_relation_matrix, ite_eq_left h]⟩
    · exact Or.inl (by simp only [rectangular_relation_matrix, ite_eq_right h])

end w_arith.AllDegreesForm_1.NumberFieldPrimeSets.Bounded_1

end
