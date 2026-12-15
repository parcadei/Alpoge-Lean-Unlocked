module
public import P.LevelAlgebraicRelationCondition_M93703

@[expose] public section

noncomputable section

namespace w_arith.AbelianHeights_1

open Matrix Complex

variable {g : ℕ}

open w_arith.AnalyticHypotheses

def diagonal_index (j : Fin g) : upper_triangular_indices g := ⟨(j, j), le_rfl⟩

def triangular_exponent_condition (m : upper_triangular_indices g → ℤ) : Prop :=
  ∀ p : upper_triangular_indices g, 2 * |m p| ≤ m (diagonal_index p.1.1) + m (diagonal_index p.1.2)

def triangular_index_weight_1 (m : upper_triangular_indices g → ℤ) : ℤ := ∑ j, m (diagonal_index j)

def theta_exponential_summand (M d : ℕ) (m : upper_triangular_indices g → ℤ) (x : polynomial_grid g → ℂ) : ℂ :=
  x none ^ d * exp (2 * Real.pi * I * ∑ p, (m p : ℂ) * x (some p) / (M : ℂ) ^ 2)

def complex_subfield (M : ℕ) : Subfield ℂ := (IntermediateField.adjoin ℚ {residue_character_component M}).toSubfield

def defined_over_with_bound (L : Subfield ℂ) (M : ℕ) (F : polynomial_index_space_1 g) : Prop :=
  ∃ (I : Type) (d : I → ℕ) (m : I → upper_triangular_indices g → ℤ) (a : I → ℂ),
    (∀ i, a i ∈ L) ∧ (∀ i, triangular_exponent_condition (m i)) ∧
    (∀ D B : ℕ, {i | d i ≤ D ∧ triangular_index_weight_1 (m i) ≤ B}.Finite) ∧
    ∀ x : complex_coordinate_domain g, HasSum (fun i => a i * theta_exponential_summand M (d i) (m i) x.1) (F.1 x) ∧
      Summable fun i => ‖a i * theta_exponential_summand M (d i) (m i) x.1‖

theorem triangular_index_weight_nonneg {m : upper_triangular_indices g → ℤ} (h : triangular_exponent_condition m) : 0 ≤ triangular_index_weight_1 m := by
  refine Finset.sum_nonneg fun j _ => ?_
  have h1 : 2 * |m (diagonal_index j)| ≤ m (diagonal_index j) + m (diagonal_index j) := h (diagonal_index j)
  have h2 := abs_nonneg (m (diagonal_index j))
  linarith

theorem triangular_exponent_condition.add {m m' : upper_triangular_indices g → ℤ} (h : triangular_exponent_condition m)
    (h' : triangular_exponent_condition m') : triangular_exponent_condition (m + m') := by
  intro p
  have h1 := h p
  have h2 := h' p
  have h3 := abs_add_le (m p) (m' p)
  simp only [Pi.add_apply]
  linarith

theorem defined_over_with_bound.mono {L L' : Subfield ℂ} {M : ℕ} {F : polynomial_index_space_1 g} (h : L ≤ L') (hF : defined_over_with_bound L M F) :
    defined_over_with_bound L' M F := by
  obtain ⟨I, d, m, a, ha, hm, hfin, hs⟩ := hF
  exact ⟨I, d, m, a, fun i => h (ha i), hm, hfin, hs⟩

private theorem triangular_exponent_zero : triangular_exponent_condition (0 : upper_triangular_indices g → ℤ) := by
  intro p
  simp

private theorem theta_summand_zero_exponent (M d : ℕ) (x : polynomial_grid g → ℂ) :
    theta_exponential_summand M d (0 : upper_triangular_indices g → ℤ) x = x none ^ d := by
  simp [theta_exponential_summand]

theorem defined_over_algebra_map {L : Subfield ℂ} (M : ℕ) {a : ℂ} (ha : a ∈ L) :
    defined_over_with_bound L M (algebraMap ℂ (polynomial_index_space_1 g) a) := by
  refine ⟨Unit, fun _ => 0, fun _ => 0, fun _ => a, fun _ => ha, fun _ => triangular_exponent_zero,
    fun _ _ => Set.toFinite _, fun x => ⟨?_, (hasSum_fintype _).summable⟩⟩
  have wed_100 : (algebraMap ℂ (polynomial_index_space_1 g) a).1 x = a := rfl
  rw [wed_100]
  convert hasSum_fintype (fun _ : Unit => a * theta_exponential_summand M 0 (0 : upper_triangular_indices g → ℤ) x.1) using 1
  simp [theta_summand_zero_exponent]

theorem distinguished_index_defined_over (L : Subfield ℂ) (M : ℕ) : defined_over_with_bound L M (distinguished_polynomial_index g) := by
  refine ⟨Unit, fun _ => 1, fun _ => 0, fun _ => 1, fun _ => L.one_mem, fun _ => triangular_exponent_zero,
    fun _ _ => Set.toFinite _, fun x => ⟨?_, (hasSum_fintype _).summable⟩⟩
  have wed_100 : (distinguished_polynomial_index g).1 x = x.1 none := rfl
  rw [wed_100]
  convert hasSum_fintype (fun _ : Unit => 1 * theta_exponential_summand M 1 (0 : upper_triangular_indices g → ℤ) x.1) using 1
  simp [theta_summand_zero_exponent]

theorem defined_over_with_bound.add {L : Subfield ℂ} {M : ℕ} {F G : polynomial_index_space_1 g} (hF : defined_over_with_bound L M F)
    (hG : defined_over_with_bound L M G) : defined_over_with_bound L M (F + G) := by
  obtain ⟨I, d, m, a, ha, hm, hfin, hs⟩ := hF
  obtain ⟨J, d', m', a', ha', hm', h_loc_13710, hs'⟩ := hG
  refine ⟨I ⊕ J, Sum.elim d d', Sum.elim m m', Sum.elim a a', ?_, ?_, ?_, fun x => ?_⟩
  · rintro (i | j)
    exacts [ha i, ha' j]
  · rintro (i | j)
    exacts [hm i, hm' j]
  · intro D B
    refine (((hfin D B).image Sum.inl).union ((h_loc_13710 D B).image Sum.inr)).subset ?_
    rintro (i | j) hi
    · exact Or.inl ⟨i, hi, rfl⟩
    · exact Or.inr ⟨j, hi, rfl⟩
  · have wed_100 : (F + G).1 x = F.1 x + G.1 x := rfl
    rw [wed_100]
    exact ⟨HasSum.sum (hs x).1 (hs' x).1, Summable.sum _ (hs x).2 (hs' x).2⟩

theorem defined_over_with_bound.smul {L : Subfield ℂ} {M : ℕ} {F : polynomial_index_space_1 g} (hF : defined_over_with_bound L M F) {a : ℂ}
    (ha : a ∈ L) : defined_over_with_bound L M (a • F) := by
  obtain ⟨I, d, m, b, hb, hm, hfin, hs⟩ := hF
  refine ⟨I, d, m, fun i => a * b i, fun i => L.mul_mem ha (hb i), hm, hfin, fun x => ?_⟩
  have wed_100 : (a • F).1 x = a * F.1 x := rfl
  rw [wed_100]
  refine ⟨?_, ?_⟩
  · simpa only [mul_assoc] using (hs x).1.mul_left a
  · simpa only [mul_assoc, norm_mul] using (hs x).2.mul_left ‖a‖

private theorem theta_summand_periodic_1 {M : ℕ} (hM : M ≠ 0) (d : ℕ) (m : upper_triangular_indices g → ℤ)
    (x : polynomial_grid g → ℂ) (p : upper_triangular_indices g) :
    theta_exponential_summand M d m (x + ((M : ℂ) ^ 2) • Pi.single (some p) 1) = theta_exponential_summand M d m x := by
  set y : polynomial_grid g → ℂ := x + ((M : ℂ) ^ 2) • Pi.single (some p) 1 with hy
  have hM2 : (M : ℂ) ^ 2 ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.mpr hM)
  have h_loc_5629 : ∀ q, (m q : ℂ) * y (some q) / (M : ℂ) ^ 2 =
      (m q : ℂ) * x (some q) / (M : ℂ) ^ 2 + if p = q then (m p : ℂ) else 0 := by
    intro q
    by_cases hq : p = q
    · subst hq
      simp only [hy, Pi.add_apply, Pi.smul_apply, Pi.single_eq_same, smul_eq_mul, mul_one, ite_true]
      field_simp
    · have hq' : (some q : polynomial_grid g) ≠ some p := fun e => hq (Option.some.inj e).symm
      simp [hy, hq, hq']
  have hsum : ∑ q, (m q : ℂ) * y (some q) / (M : ℂ) ^ 2 =
      ∑ q, (m q : ℂ) * x (some q) / (M : ℂ) ^ 2 + (m p : ℂ) := by
    rw [Finset.sum_congr rfl fun q _ => h_loc_5629 q, Finset.sum_add_distrib, Finset.sum_ite_eq]
    simp
  have hnone : y none = x none := by
    simp [hy]
  have parabolic_lie_automorphism_exp_of_nilpotent_ad : exp (2 * Real.pi * I * (m p : ℂ)) = 1 := by
    rw [show 2 * (Real.pi : ℂ) * I * (m p : ℂ) = (m p : ℂ) * (2 * Real.pi * I) by ring]
    exact exp_int_mul_two_pi_mul_I (m p)
  unfold theta_exponential_summand
  rw [hnone, hsum, mul_add, exp_add, parabolic_lie_automorphism_exp_of_nilpotent_ad, mul_one]

theorem defined_over_with_bound.exists_lattice_multiplier {L : Subfield ℂ} {M : ℕ} {F : polynomial_index_space_1 g} (hF : defined_over_with_bound L M F)
    (x : complex_coordinate_domain g) (p : upper_triangular_indices g) (hx : x.1 + ((M : ℂ) ^ 2) • Pi.single (some p) 1 ∈ complex_coordinate_domain g) :
    F.1 ⟨_, hx⟩ = F.1 x := by
  rcases eq_or_ne M 0 with rfl | hM
  · have hxx : (⟨_, hx⟩ : complex_coordinate_domain g) = x := Subtype.ext (by simp)
    rw [hxx]
  obtain ⟨I, d, m, a, -, -, -, hs⟩ := hF
  have h1 := (hs ⟨_, hx⟩).1
  have h2 := (hs x).1
  simp only [theta_summand_periodic_1 hM] at h1
  exact h1.unique h2

end w_arith.AbelianHeights_1
