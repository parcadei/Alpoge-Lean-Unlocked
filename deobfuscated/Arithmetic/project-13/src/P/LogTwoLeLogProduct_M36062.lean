import P.AdmissibleHeightParameters_M54509

section

open scoped NNReal BigOperators

noncomputable section

namespace w_arith.E.ArithmeticHypotheses
open Ari_102 Ari_102.number_field_zeta_condition Ari_102.Pri_101 MetricCone Con_101

theorem finite_prime_condition_holds_2 : sublattice_degree_inequalities := by
  intro A d U U' hU hU'
  have sup := d.generated_sup_and_bound hU hU'
  rw [Fintype.card_unit, Nat.cast_one] at sup
  have h0 : 0 ≤ ∑' ℓ : Nat.Primes, Real.log ℓ * A.prime_local_discrepancy ℓ U U' :=
    tsum_nonneg fun _ => mul_nonneg (Real.log_natCast_nonneg _) ENNReal.toReal_nonneg
  have hs := d.nonpos _ (DenseRationalPlaceSystem.generated_sublattice_sup hU hU')
  have hi := d.nonpos _ (DenseRationalPlaceSystem.generated_sublattice_inf hU hU')
  unfold subspace_pair_measure
  exact ⟨h0, by linarith, by linarith, by linarith⟩

theorem multivariate_elimination_hypothesis_holds : multivariate_elimination_hypothesis := by
  intro hI A d α f D x hx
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
    obtain ⟨-, -, h, -⟩ := hI A d _ _ coordinate_exponent_2 wz
    refine ⟨DenseRationalPlaceSystem.generated_sublattice_sup coordinate_exponent_2 wz, ?_⟩
    change -d.deg (y.eval f ⊔ z.eval f) + 4 ≤ ((atom_count y + atom_count z : ℕ) : ℝ) * (D + 4)
    push_cast
    linarith
  | inf y z ih ih' =>
    obtain ⟨coordinate_exponent_2, exists_gl_of_dyadic_inverse⟩ := ih hx.1
    obtain ⟨wz, derivation_eq_on_transcendence_basis⟩ := ih' hx.2
    obtain ⟨-, -, -, h⟩ := hI A d _ _ coordinate_exponent_2 wz
    refine ⟨DenseRationalPlaceSystem.generated_sublattice_inf coordinate_exponent_2 wz, ?_⟩
    change -d.deg (y.eval f ⊓ z.eval f) + 4 ≤ ((atom_count y + atom_count z : ℕ) : ℝ) * (D + 4)
    push_cast
    linarith

private theorem log_two_le_log_product (P : Nat.Primes) : Real.log 2 ≤ Real.log (P : ℕ) :=
  Real.log_le_log two_pos (by exact_mod_cast P.2.two_le)

private theorem log_two_mul_le_prime_log_mul {f : Nat.Primes → ℝ} {η : ℝ} (hη : 0 < η) (P : Nat.Primes)
    (h : η < f P) :
    η * Real.log 2 ≤ Real.log (P : ℕ) * f P := by
  rw [mul_comm η]
  exact mul_le_mul (log_two_le_log_product P) h.le hη.le ((Real.log_pos one_lt_two).le.trans (log_two_le_log_product P))

theorem lie_algebra_extension : extended_lie_algebra := by
  intro f X η hf hs hX hη
  have hc : 0 < η * Real.log 2 := mul_pos hη (Real.log_pos one_lt_two)
  have ev := hs.tendsto_cofinite_zero.eventually (gt_mem_nhds hc)
  have hfin : {P : Nat.Primes | η < f P}.Finite :=
    (Filter.eventually_cofinite.1 ev).subset fun P hP => not_lt.2 (log_two_mul_le_prime_log_mul hη P hP)
  refine ⟨hfin.toFinset, ?_, fun P hP => ?_⟩
  · rw [le_div_iff₀ hc]
    calc (hfin.toFinset.card : ℝ) * (η * Real.log 2) = ∑ P ∈ hfin.toFinset, η * Real.log 2 := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ P ∈ hfin.toFinset, Real.log (P : ℕ) * f P :=
          Finset.sum_le_sum fun P hP => log_two_mul_le_prime_log_mul hη P (hfin.mem_toFinset.1 hP)
      _ ≤ ∑' P : Nat.Primes, Real.log (P : ℕ) * f P :=
          hs.sum_le_tsum _ fun P _ => mul_nonneg
              ((Real.log_pos one_lt_two).le.trans (log_two_le_log_product P)) (hf P)
      _ ≤ X := hX
  · by_contra h
    exact hP (hfin.mem_toFinset.2 (not_le.1 h))

theorem prime_set_condition_holds_1 : singleton_height_prime_set_condition := by
  classical
  intro s f X η hf hX hη
  have hc : 0 < η * Real.log 2 := mul_pos hη (Real.log_pos one_lt_two)
  refine ⟨s.filter fun P => η < f P, Finset.filter_subset _ _, ?_, fun P hPs hP => ?_⟩
  · rw [le_div_iff₀ hc]
    calc ((s.filter fun P => η < f P).card : ℝ) * (η * Real.log 2)
          = ∑ P ∈ s.filter fun P => η < f P, η * Real.log 2 := by
            rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ P ∈ s.filter fun P => η < f P, Real.log (P : ℕ) * f P :=
          Finset.sum_le_sum fun P hP => log_two_mul_le_prime_log_mul hη P (Finset.mem_filter.1 hP).2
      _ ≤ ∑ P ∈ s, Real.log (P : ℕ) * f P :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun P hP _ =>
            mul_nonneg ((Real.log_pos one_lt_two).le.trans (log_two_le_log_product P)) (hf P hP)
      _ ≤ X := hX
  · by_contra h
    exact hP (Finset.mem_filter.2 ⟨hPs, not_le.1 h⟩)

private theorem exists_atom_of_prime {α : Type} {q : α → Prop} : ∀ {x : BoundedLatticePairs α}, x.box_parametrization_principle q → ∃ a, q a
  | .atom a, h => ⟨a, h⟩
  | .sup x _, h => exists_atom_of_prime (x := x) h.1
  | .inf x _, h => exists_atom_of_prime (x := x) h.1

private theorem bounded_sublattice_parametrization (h_loc_7959 : extended_lie_algebra) (hI : sublattice_degree_inequalities) (hW : singleton_height_bound_iff) (A : DenseRationalPlaceSystem) (d : SubspaceDegree A)
    {α : Type}
    (f : α → A.M.Sub Unit) (D η N : ℝ) (hη : 0 < η) (hD : 0 ≤ D + 4) (x : BoundedLatticePairs α)
    (hx : x.box_parametrization_principle (fun a => A.GeneratedSublattice (f a) ∧ -D ≤ d.deg (f a))) (hN : (atom_count x : ℝ) ≤ N) :
    ∃ B : Finset Nat.Primes, (B.card : ℝ) ≤
        ((atom_count x : ℝ) - 1) * ((4 + N * (D + 4)) / (η * Real.log 2)) ∧
      ∀ P, P ∉ B → local_lattice_cost A P f x ≤ ((atom_count x : ℝ) - 1) * η := by
  classical
  induction x with
  | atom a =>
    refine ⟨∅, ?_, fun P _ => ?_⟩
    · change ((∅ : Finset Nat.Primes).card : ℝ) ≤ (((1 : ℕ) : ℝ) - 1) * _
      simp
    · change (0 : ℝ) ≤ (((1 : ℕ) : ℝ) - 1) * η
      simp
  | sup y z ih ih' =>
    have en : ((atom_count (BoundedLatticePairs.sup y z) : ℕ) : ℝ) = atom_count y + atom_count z := by
      change ((atom_count y + atom_count z : ℕ) : ℝ) = _
      push_cast; rfl
    have hN' : (atom_count y : ℝ) + atom_count z ≤ N := en ▸ hN
    have h_loc_21957 : (0 : ℝ) ≤ atom_count y := Nat.cast_nonneg _
    have matrix_condition_of_sublevel_bound : (0 : ℝ) ≤ atom_count z := Nat.cast_nonneg _
    obtain ⟨h_arg_973, h_loc_8880, hy⟩ := ih hx.1 (by linarith)
    obtain ⟨SeparatingRingProjections, h_mem_1702, hz⟩ := ih' hx.2 (by linarith)
    obtain ⟨coordinate_exponent_2, exists_gl_of_dyadic_inverse⟩ := hW A d α f D y hx.1
    obtain ⟨wz, derivation_eq_on_transcendence_basis⟩ := hW A d α f D z hx.2
    obtain ⟨-, hi, -, -⟩ := hI A d _ _ coordinate_exponent_2 wz
    unfold subspace_pair_measure at hi
    have h_loc_9999 : ((atom_count y : ℝ) + atom_count z) * (D + 4) ≤ N * (D + 4) := mul_le_mul_of_nonneg_right hN' hD
    obtain ⟨tensor_parameter_relations, h_loc_490, ho⟩ := h_loc_7959 (fun P => A.prime_local_discrepancy P (y.eval f) (z.eval f)) (4 + N * (D + 4)) η
      (fun P => ENNReal.toReal_nonneg) (FinitePrimeBounds_1.summable_log_prime_discrepancy d coordinate_exponent_2 wz) (by
        show ∑' P : Nat.Primes, Real.log (P : ℕ) * A.prime_local_discrepancy P (y.eval f) (z.eval f) ≤ _
        linarith) hη
    refine ⟨h_arg_973 ∪ SeparatingRingProjections ∪ tensor_parameter_relations, ?_, fun P hP => ?_⟩
    · have c1 := Finset.card_union_le (h_arg_973 ∪ SeparatingRingProjections) tensor_parameter_relations
      have c2 := Finset.card_union_le h_arg_973 SeparatingRingProjections
      have hc : ((h_arg_973 ∪ SeparatingRingProjections ∪ tensor_parameter_relations).card : ℝ) ≤ h_arg_973.card + SeparatingRingProjections.card + tensor_parameter_relations.card := by
        exact_mod_cast c1.trans (Nat.add_le_add_right c2 _)
      rw [en]
      linarith
    · simp only [Finset.mem_union, not_or] at hP
      have e1 := hy P hP.1.1
      have e2 := hz P hP.1.2
      have spe_100 : A.prime_local_discrepancy P (y.eval f) (z.eval f) ≤ η := ho P hP.2
      change local_lattice_cost A P f y + local_lattice_cost A P f z + A.prime_local_discrepancy P (y.eval f) (z.eval f) ≤ _
      rw [en]
      linarith
  | inf y z ih ih' =>
    have en : ((atom_count (BoundedLatticePairs.inf y z) : ℕ) : ℝ) = atom_count y + atom_count z := by
      change ((atom_count y + atom_count z : ℕ) : ℝ) = _
      push_cast; rfl
    have hN' : (atom_count y : ℝ) + atom_count z ≤ N := en ▸ hN
    have h_loc_21957 : (0 : ℝ) ≤ atom_count y := Nat.cast_nonneg _
    have matrix_condition_of_sublevel_bound : (0 : ℝ) ≤ atom_count z := Nat.cast_nonneg _
    obtain ⟨h_arg_973, h_loc_8880, hy⟩ := ih hx.1 (by linarith)
    obtain ⟨SeparatingRingProjections, h_mem_1702, hz⟩ := ih' hx.2 (by linarith)
    obtain ⟨coordinate_exponent_2, exists_gl_of_dyadic_inverse⟩ := hW A d α f D y hx.1
    obtain ⟨wz, derivation_eq_on_transcendence_basis⟩ := hW A d α f D z hx.2
    obtain ⟨-, hi, -, -⟩ := hI A d _ _ coordinate_exponent_2 wz
    unfold subspace_pair_measure at hi
    have h_loc_9999 : ((atom_count y : ℝ) + atom_count z) * (D + 4) ≤ N * (D + 4) := mul_le_mul_of_nonneg_right hN' hD
    obtain ⟨tensor_parameter_relations, h_loc_490, ho⟩ := h_loc_7959 (fun P => A.prime_local_discrepancy P (y.eval f) (z.eval f)) (4 + N * (D + 4)) η
      (fun P => ENNReal.toReal_nonneg) (FinitePrimeBounds_1.summable_log_prime_discrepancy d coordinate_exponent_2 wz) (by
        show ∑' P : Nat.Primes, Real.log (P : ℕ) * A.prime_local_discrepancy P (y.eval f) (z.eval f) ≤ _
        linarith) hη
    refine ⟨h_arg_973 ∪ SeparatingRingProjections ∪ tensor_parameter_relations, ?_, fun P hP => ?_⟩
    · have c1 := Finset.card_union_le (h_arg_973 ∪ SeparatingRingProjections) tensor_parameter_relations
      have c2 := Finset.card_union_le h_arg_973 SeparatingRingProjections
      have hc : ((h_arg_973 ∪ SeparatingRingProjections ∪ tensor_parameter_relations).card : ℝ) ≤ h_arg_973.card + SeparatingRingProjections.card + tensor_parameter_relations.card := by
        exact_mod_cast c1.trans (Nat.add_le_add_right c2 _)
      rw [en]
      linarith
    · simp only [Finset.mem_union, not_or] at hP
      have e1 := hy P hP.1.1
      have e2 := hz P hP.1.2
      have spe_100 : A.prime_local_discrepancy P (y.eval f) (z.eval f) ≤ η := ho P hP.2
      change local_lattice_cost A P f y + local_lattice_cost A P f z + A.prime_local_discrepancy P (y.eval f) (z.eval f) ≤ _
      rw [en]
      linarith

theorem prime_norm_estimate_1 : lie_word_functionals_of_exponents := by
  intro h_loc_7959 hI hW A d α f D η x hx hη
  obtain ⟨a, weight_add, ha⟩ := exists_atom_of_prime hx
  have hD : 0 ≤ D := by linarith [d.nonpos _ weight_add]
  obtain ⟨B, hB, hP⟩ := bounded_sublattice_parametrization h_loc_7959 hI hW A d f D η (atom_count x) hη (by linarith) x hx le_rfl
  have hn : (0 : ℝ) ≤ atom_count x := Nat.cast_nonneg _
  have hK : 0 ≤ (4 + (atom_count x : ℝ) * (D + 4)) / (η * Real.log 2) :=
    div_nonneg (add_nonneg (by norm_num) (mul_nonneg hn (by linarith)))
      (mul_pos hη (Real.log_pos one_lt_two)).le
  refine ⟨B, ?_, fun P h => (hP P h).trans (by linarith)⟩
  rw [mul_div_assoc]
  linarith

end w_arith.E.ArithmeticHypotheses
