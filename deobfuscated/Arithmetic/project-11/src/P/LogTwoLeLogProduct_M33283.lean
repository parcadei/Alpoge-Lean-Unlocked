import P.LocalPairWeight_M99433
import P.CompactChartDensityGluing_M24585

namespace ExplicitBounds_1.PrimeIndexedFamilies
open Ari_102 Ari_102.number_field_zeta_condition Ari_102.Pri_101 MetricCone Con_101

theorem prime_finset_auxiliary_bound : finite_prime_condition_4 := by
  intro A d U U' hU hU'
  have h := d.generated_sup_and_bound hU hU'
  rw [Fintype.card_unit, Nat.cast_one] at h
  have hs := d.nonpos _ (DenseRationalPlaceSystem.generated_sublattice_sup hU hU')
  have hi := d.nonpos _ (DenseRationalPlaceSystem.generated_sublattice_inf hU hU')
  have h0 : 0 ≤ rational_place_distance A U U' :=
    tsum_nonneg fun _ => mul_nonneg (Real.log_natCast_nonneg _) ENNReal.toReal_nonneg
  unfold rational_place_distance at h0 ⊢
  exact ⟨h0, by linarith, by linarith, by linarith⟩

theorem prime_cutoff_condition_holds_1 : prime_cutoff_condition := by
  intro A d α f D x hx
  induction x with
  | atom a =>
    obtain ⟨weight_add, ha⟩ := hx
    refine ⟨weight_add, ?_⟩
    change -d.deg (f a) + 4 ≤ ((1 : ℕ) : ℝ) * (D + 4)
    rw [Nat.cast_one, one_mul]
    linarith
  | sup y z ih ih' =>
    obtain ⟨coordinate_exponent_2, exists_gl_of_dyadic_inverse⟩ := ih hx.1
    obtain ⟨wz, derivation_eq_on_transcendence_basis⟩ := ih' hx.2
    obtain ⟨-, -, h, -⟩ := prime_finset_auxiliary_bound A d _ _ coordinate_exponent_2 wz
    refine ⟨DenseRationalPlaceSystem.generated_sublattice_sup coordinate_exponent_2 wz, ?_⟩
    change -d.deg (y.eval f ⊔ z.eval f) + 4 ≤ ((atom_count_1 y + atom_count_1 z : ℕ) : ℝ) * (D + 4)
    push_cast
    linarith
  | inf y z ih ih' =>
    obtain ⟨coordinate_exponent_2, exists_gl_of_dyadic_inverse⟩ := ih hx.1
    obtain ⟨wz, derivation_eq_on_transcendence_basis⟩ := ih' hx.2
    obtain ⟨-, -, -, h⟩ := prime_finset_auxiliary_bound A d _ _ coordinate_exponent_2 wz
    refine ⟨DenseRationalPlaceSystem.generated_sublattice_inf coordinate_exponent_2 wz, ?_⟩
    change -d.deg (y.eval f ⊓ z.eval f) + 4 ≤ ((atom_count_1 y + atom_count_1 z : ℕ) : ℝ) * (D + 4)
    push_cast
    linarith

private theorem log_two_le_log_product (P : Nat.Primes) : Real.log 2 ≤ Real.log (P : ℕ) :=
  Real.log_le_log two_pos (mod_cast P.2.two_le)

private theorem log_two_mul_le_prime_log_mul {f : Nat.Primes → ℝ} {η : ℝ} (hη : 0 < η) (P : Nat.Primes)
    (h : η < f P) : η * Real.log 2 ≤ Real.log (P : ℕ) * f P := by
  rw [mul_comm η]
  exact mul_le_mul (log_two_le_log_product P) h.le hη.le (Real.log_natCast_nonneg _)

theorem finite_prime_estimate_6 : prime_support_condition := by
  classical
  intro s f X η hf hX hη
  refine ⟨s.filter (η < f ·), Finset.filter_subset _ _, ?_, fun P hPs hP => ?_⟩
  · rw [le_div_iff₀ (mul_pos hη (Real.log_pos one_lt_two)), ← nsmul_eq_mul, ← Finset.sum_const]
    refine (Finset.sum_le_sum fun P hP => log_two_mul_le_prime_log_mul hη P (Finset.mem_filter.1 hP).2).trans
      (le_trans ?_ hX)
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun P hP _ =>
      mul_nonneg (Real.log_natCast_nonneg _) (hf P hP)
  · exact not_lt.1 fun h => hP (Finset.mem_filter.2 ⟨hPs, h⟩)

theorem prime_support_estimate_1 : place_degree_condition_1 := by
  intro f X η hf hs hX hη
  have hc : 0 < η * Real.log 2 := mul_pos hη (Real.log_pos one_lt_two)
  have hfin : {P : Nat.Primes | η < f P}.Finite :=
    (Filter.eventually_cofinite.1 (hs.tendsto_cofinite_zero.eventually (gt_mem_nhds hc))).subset
      fun P hP => not_lt.2 (log_two_mul_le_prime_log_mul hη P hP)
  obtain ⟨B, -, hB, hP⟩ := finite_prime_estimate_6 hfin.toFinset f X η (fun P _ => hf P)
    ((hs.sum_le_tsum _ fun P _ => mul_nonneg (Real.log_natCast_nonneg _) (hf P)).trans hX) hη
  exact ⟨B, hB, fun P h_loc_24806 => not_lt.1 fun h => not_lt.2 (hP P (hfin.mem_toFinset.2 h) h_loc_24806) h⟩

private theorem exists_atom_of_prime {α : Type} {q : α → Prop} : ∀ {x : BoundedLatticePairs α}, x.box_parametrization_principle q → ∃ a, q a
  | .atom a, h => ⟨a, h⟩
  | .sup x _, h => exists_atom_of_prime (x := x) h.1
  | .inf x _, h => exists_atom_of_prime (x := x) h.1

private theorem box_parametrization_of_degree_bounds (A : DenseRationalPlaceSystem) (d : SubspaceDegree A) {α : Type} (f : α → A.M.Sub Unit)
    (D η N : ℝ) (hη : 0 < η) (hD : 0 ≤ D + 4) (y z : BoundedLatticePairs α)
    (hy : y.box_parametrization_principle (fun a => A.GeneratedSublattice (f a) ∧ -D ≤ d.deg (f a)))
    (hz : z.box_parametrization_principle (fun a => A.GeneratedSublattice (f a) ∧ -D ≤ d.deg (f a)))
    (hN : ((atom_count_1 y + atom_count_1 z : ℕ) : ℝ) ≤ N)
    (ihy : (atom_count_1 y : ℝ) ≤ N → ∃ B : Finset Nat.Primes,
      (B.card : ℝ) ≤ ((atom_count_1 y : ℝ) - 1) * ((4 + N * (D + 4)) / (η * Real.log 2)) ∧
      ∀ P, P ∉ B → evaluate_prime_expression A P f y ≤ ((atom_count_1 y : ℝ) - 1) * η)
    (ihz : (atom_count_1 z : ℝ) ≤ N → ∃ B : Finset Nat.Primes,
      (B.card : ℝ) ≤ ((atom_count_1 z : ℝ) - 1) * ((4 + N * (D + 4)) / (η * Real.log 2)) ∧
      ∀ P, P ∉ B → evaluate_prime_expression A P f z ≤ ((atom_count_1 z : ℝ) - 1) * η) :
    ∃ B : Finset Nat.Primes, (B.card : ℝ) ≤
        (((atom_count_1 y + atom_count_1 z : ℕ) : ℝ) - 1) * ((4 + N * (D + 4)) / (η * Real.log 2)) ∧
      ∀ P, P ∉ B → evaluate_prime_expression A P f y + evaluate_prime_expression A P f z +
        A.prime_local_discrepancy P (y.eval f) (z.eval f) ≤ (((atom_count_1 y + atom_count_1 z : ℕ) : ℝ) - 1) * η := by
  push_cast at hN ⊢
  have ny : (0 : ℝ) ≤ atom_count_1 y := Nat.cast_nonneg _
  have nz : (0 : ℝ) ≤ atom_count_1 z := Nat.cast_nonneg _
  obtain ⟨h_arg_973, h_loc_8880, hy'⟩ := ihy (by linarith)
  obtain ⟨SeparatingRingProjections, h_mem_1702, hz'⟩ := ihz (by linarith)
  obtain ⟨coordinate_exponent_2, exists_gl_of_dyadic_inverse⟩ := prime_cutoff_condition_holds_1 A d α f D y hy
  obtain ⟨wz, derivation_eq_on_transcendence_basis⟩ := prime_cutoff_condition_holds_1 A d α f D z hz
  obtain ⟨-, hi, -, -⟩ := prime_finset_auxiliary_bound A d _ _ coordinate_exponent_2 wz
  have h_loc_9999 := mul_le_mul_of_nonneg_right hN hD
  obtain ⟨tensor_parameter_relations, h_loc_490, ho⟩ := prime_support_estimate_1 (fun P => A.prime_local_discrepancy P (y.eval f) (z.eval f))
    (4 + N * (D + 4)) η (fun P => ENNReal.toReal_nonneg) (FinitePrimeBounds_1.summable_log_prime_discrepancy d coordinate_exponent_2 wz)
    (by unfold rational_place_distance at hi; linarith) hη
  refine ⟨h_arg_973 ∪ SeparatingRingProjections ∪ tensor_parameter_relations, ?_, fun P hP => ?_⟩
  · have hc : ((h_arg_973 ∪ SeparatingRingProjections ∪ tensor_parameter_relations).card : ℝ) ≤ h_arg_973.card + SeparatingRingProjections.card + tensor_parameter_relations.card := by
      exact_mod_cast (Finset.card_union_le _ _).trans
        (Nat.add_le_add_right (Finset.card_union_le _ _) _)
    linarith
  · simp only [Finset.mem_union, not_or] at hP
    linarith [hy' P hP.1.1, hz' P hP.1.2, ho P hP.2]

private theorem exists_uniform_lattice_bound_2 (A : DenseRationalPlaceSystem) (d : SubspaceDegree A) {α : Type}
    (f : α → A.M.Sub Unit) (D η N : ℝ) (hη : 0 < η) (hD : 0 ≤ D + 4) (x : BoundedLatticePairs α)
    (hx : x.box_parametrization_principle (fun a => A.GeneratedSublattice (f a) ∧ -D ≤ d.deg (f a))) (hN : (atom_count_1 x : ℝ) ≤ N) :
    ∃ B : Finset Nat.Primes,
      (B.card : ℝ) ≤ ((atom_count_1 x : ℝ) - 1) * ((4 + N * (D + 4)) / (η * Real.log 2)) ∧
      ∀ P, P ∉ B → evaluate_prime_expression A P f x ≤ ((atom_count_1 x : ℝ) - 1) * η := by
  induction x with
  | atom a => exact ⟨∅, by simp [atom_count_1], fun P _ => by simp [atom_count_1, evaluate_prime_expression]⟩
  | sup y z ih ih' =>
    exact box_parametrization_of_degree_bounds A d f D η N hη hD y z hx.1 hx.2 hN (ih hx.1) (ih' hx.2)
  | inf y z ih ih' =>
    exact box_parametrization_of_degree_bounds A d f D η N hη hD y z hx.1 hx.2 hN (ih hx.1) (ih' hx.2)

theorem prime_box_estimate : rational_place_condition_5 := by
  intro A d α f D η x hx hη
  obtain ⟨a, weight_add, ha⟩ := exists_atom_of_prime hx
  have hD : 0 ≤ D := by linarith [d.nonpos _ weight_add]
  obtain ⟨B, hB, hP⟩ :=
    exists_uniform_lattice_bound_2 A d f D η _ hη (by linarith) x hx le_rfl
  have hn : (0 : ℝ) ≤ atom_count_1 x := Nat.cast_nonneg _
  have hK : 0 ≤ (4 + (atom_count_1 x : ℝ) * (D + 4)) / (η * Real.log 2) :=
    div_nonneg (by positivity) (mul_pos hη (Real.log_pos one_lt_two)).le
  refine ⟨B, ?_, fun P h => (hP P h).trans (by linarith)⟩
  rw [mul_div_assoc]
  linarith

end ExplicitBounds_1.PrimeIndexedFamilies
