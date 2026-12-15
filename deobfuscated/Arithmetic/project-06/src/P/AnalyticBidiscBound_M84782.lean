module
public import P.DerivationCharPowEqZero_M48385
public import P.ResidueChangeOfVariable_M36473

@[expose] public section

noncomputable section

open has_bounded_polynomial_representation.V IntermediateField
open scoped WithZero

namespace IntermediateFieldArithmetic

variable {k F : Type} [Field k] [IsAlgClosed k] [Field F] [Algebra k F] [Mie_100 k F]

variable (p : ℕ) [Fact p.Prime] [CharP F p] {x : F}

private theorem frobenius_expansion (hx : valuation_tuple_condition k x) (h : F) :
    h = ∑ i : Fin p, prime_progression p x h i ^ p * x ^ (i : ℕ) := by
  have hu := exists_unique_frobenius_expansion p hx h
  rw [prime_progression, dite_eq_left hu]
  exact hu.exists.choose_spec

private theorem mul_add_eq_neg_one_iff {m : ℤ} {i : ℕ} (hi : i < p) :
    (p : ℤ) * m + i = -1 ↔ m = -1 ∧ i = p - 1 := by
  have hp : 1 ≤ p := (Fact.out : p.Prime).one_lt.le
  have hp' : (1 : ℤ) ≤ p := by exact_mod_cast hp
  have hi' : (i : ℤ) < p := by exact_mod_cast hi
  have mul_vec_mem_kernel : (0 : ℤ) ≤ i := by positivity
  constructor
  · intro h
    have hm : m = -1 := by
      rcases lt_trichotomy m (-1) with hm | hm | hm
      · have : (p : ℤ) * m ≤ p * (-2) := mul_le_mul_of_nonneg_left (by omega) (by positivity)
        linarith
      · exact hm
      · have : (p : ℤ) * 0 ≤ p * m := mul_le_mul_of_nonneg_left (by omega) (by positivity)
        linarith
    subst hm
    exact ⟨rfl, by omega⟩
  · rintro ⟨rfl, rfl⟩
    push_cast [Nat.cast_sub hp]
    ring

omit [IsAlgClosed k] [Mie_100 k F] [CharP F p] in
private theorem order_le_mul_coeff_add_index (P : PadicComplexValuation k F) {u : F} (hu : P.valuation_pow_degree_le_of_total_degree_le u = 1) (c : Fin p → F) {g : F}
    (hg : g = ∑ i : Fin p, c i ^ p * u ^ (i : ℕ)) (j : Fin p) (hj : c j ≠ 0) :
    P.valuation_pow_degree_le_of_total_degree_le g ≤ p * P.valuation_pow_degree_le_of_total_degree_le (c j) + (j : ℕ) := by
  have u0 : u ≠ 0 := by
    rintro rfl
    simp [PadicComplexValuation.valuation_pow_degree_le_of_total_degree_le] at hu
  set a : Fin p → F := fun i => c i ^ p * u ^ (i : ℕ) with ha
  have h_ne_zero_980 : ∀ i, c i ≠ 0 → P.valuation_pow_degree_le_of_total_degree_le (a i) = p * P.valuation_pow_degree_le_of_total_degree_le (c i) + (i : ℕ) := fun i hi => by
    rw [ha, P.valuation_exponent_mul (pow_ne_zero _ hi) (pow_ne_zero _ u0), ← zpow_natCast (c i),
      ← zpow_natCast u, P.valuation_exponent_zpow_1, P.valuation_exponent_zpow_1, hu, mul_one]
  have modular_entry_ne_zero : ∀ i, c i ≠ 0 → a i ≠ 0 := fun i hi =>
    mul_ne_zero (pow_ne_zero _ hi) (pow_ne_zero _ u0)
  have : Nonempty (Fin p) := ⟨j⟩
  obtain ⟨i₀, -, hmax⟩ := Finset.exists_max_image Finset.univ (fun i => P.1 (a i))
    Finset.univ_nonempty
  have hj0 : P.1 (a j) ≠ 0 := (map_ne_zero _).2 (modular_entry_ne_zero j hj)
  have hi₀ : a i₀ ≠ 0 := by
    intro e
    have := hmax j (Finset.mem_univ _)
    rw [e, map_zero] at this
    exact hj0 (le_antisymm this zero_le)
  have hc₀ : c i₀ ≠ 0 := by
    intro e
    exact hi₀ (by simp [ha, e, (Fact.out : p.Prime).ne_zero])
  have hlt : ∀ i ∈ Finset.univ.erase i₀, P.1 (a i) < P.1 (a i₀) := by
    intro i hi
    have eva_108 : i ≠ i₀ := Finset.ne_of_mem_erase hi
    by_cases hci : c i = 0
    · rw [show a i = 0 by simp [ha, hci, (Fact.out : p.Prime).ne_zero], map_zero]
      exact zero_lt_iff.2 ((map_ne_zero _).2 hi₀)
    refine lt_of_le_of_ne (hmax i (Finset.mem_univ _)) fun e => eva_108 ?_
    have e' : P.valuation_pow_degree_le_of_total_degree_le (a i) = P.valuation_pow_degree_le_of_total_degree_le (a i₀) := by rw [PadicComplexValuation.valuation_pow_degree_le_of_total_degree_le, PadicComplexValuation.valuation_pow_degree_le_of_total_degree_le, e]
    rw [h_ne_zero_980 i hci, h_ne_zero_980 i₀ hc₀] at e'
    have hi' : ((i : ℕ) : ℤ) < p := by exact_mod_cast i.2
    have hi₀' : ((i₀ : ℕ) : ℤ) < p := by exact_mod_cast i₀.2
    have key : ((i : ℕ) : ℤ) - (i₀ : ℕ) = p * (P.valuation_pow_degree_le_of_total_degree_le (c i₀) - P.valuation_pow_degree_le_of_total_degree_le (c i)) := by linarith
    have hp0 : (0 : ℤ) ≤ p := by positivity
    rcases lt_trichotomy (P.valuation_pow_degree_le_of_total_degree_le (c i₀) - P.valuation_pow_degree_le_of_total_degree_le (c i)) 0 with hm | hm | hm
    · have : (p : ℤ) * (P.valuation_pow_degree_le_of_total_degree_le (c i₀) - P.valuation_pow_degree_le_of_total_degree_le (c i)) ≤ p * (-1) :=
        mul_le_mul_of_nonneg_left (by omega) hp0
      have : (0 : ℤ) ≤ (i : ℕ) := by positivity
      linarith
    · rw [hm, mul_zero, sub_eq_zero] at key
      exact Fin.ext (by exact_mod_cast key)
    · have : (p : ℤ) * 1 ≤ p * (P.valuation_pow_degree_le_of_total_degree_le (c i₀) - P.valuation_pow_degree_le_of_total_degree_le (c i)) :=
        mul_le_mul_of_nonneg_left (by omega) hp0
      have : (0 : ℤ) ≤ (i₀ : ℕ) := by positivity
      linarith
  have hg' : P.1 g = P.1 (a i₀) := by
    rw [hg, ← Finset.add_sum_erase _ _ (Finset.mem_univ i₀)]
    exact P.1.map_add_eq_of_lt_left (P.1.map_sum_lt ((map_ne_zero _).2 hi₀) hlt)
  have hle : P.1 (a j) ≤ P.1 (a i₀) := hmax j (Finset.mem_univ _)
  have hg0 : g ≠ 0 := by
    intro e
    rw [e, map_zero] at hg'
    exact (map_ne_zero _).2 hi₀ hg'.symm
  rw [P.valuation_eq_exp_neg_valuation_exponent (modular_entry_ne_zero j hj), P.valuation_eq_exp_neg_valuation_exponent hi₀, WithZero.exp_le_exp, neg_le_neg_iff] at hle
  have : P.valuation_pow_degree_le_of_total_degree_le g = P.valuation_pow_degree_le_of_total_degree_le (a i₀) := by rw [PadicComplexValuation.valuation_pow_degree_le_of_total_degree_le, PadicComplexValuation.valuation_pow_degree_le_of_total_degree_le, hg']
  rw [this, ← h_ne_zero_980 j hj]
  exact hle

private theorem order_le_mul_shift_add (P : PadicComplexValuation k F) {g : F} (hc : field_shift p P.u g ≠ 0) :
    P.valuation_pow_degree_le_of_total_degree_le g ≤ p * P.valuation_pow_degree_le_of_total_degree_le (field_shift p P.u g) + (p - 1 : ℕ) :=
  order_le_mul_coeff_add_index p P P.uniformizer_spec.2.1 _ (frobenius_expansion p (padic_complex_valuation_bound P) g)
    ⟨p - 1, Nat.sub_lt (Fact.out : p.Prime).pos one_pos⟩ hc

theorem order_le_shift_add_order (hx : valuation_tuple_condition k x) (P : PadicComplexValuation k F) {h : F} (hh : h ≠ 0)
    (hc : field_shift p x h ≠ 0) :
    (P.valuation_pow_degree_le_of_total_degree_le h + order_at_place k x P) / (p : ℤ) ≤ P.valuation_pow_degree_le_of_total_degree_le (field_shift p x h) + order_at_place k x P := by
  have hu := padic_complex_valuation_bound (k := k) P
  have hd : rat_func_derivation k P.u x ≠ 0 := (parameter_iff_derivation_ne_zero hu).1 hx
  have h_loc_22205 := field_shift_change_variable p hu hx h
  have hc' : field_shift p P.u (h * rat_func_derivation k P.u x) ≠ 0 := by
    rw [h_loc_22205]
    exact mul_ne_zero hc hd
  have key := order_le_mul_shift_add p P hc'
  rw [h_loc_22205, P.valuation_exponent_mul hc hd, P.valuation_exponent_mul hh hd] at key
  have hp : 1 ≤ p := (Fact.out : p.Prime).one_lt.le
  have hp0 : (0 : ℤ) < p := by exact_mod_cast hp
  push_cast [Nat.cast_sub hp] at key
  rw [order_at_place, ← Int.lt_add_one_iff, Int.ediv_lt_iff_lt_mul hp0]
  nlinarith

private theorem residue_sum_1 (P : PadicComplexValuation k F) {ι : Type} (s : Finset ι) (f : ι → F) :
    exists_surjective_residue_map_1 k P.u P (∑ i ∈ s, f i) = ∑ i ∈ s, exists_surjective_residue_map_1 k P.u P (f i) := by
  classical
  have hu := padic_complex_valuation_bound (k := k) P
  refine Finset.induction_on s (by simpa using residue_map_mul_constant hu P 0 0) ?_
  intro a s ha ih
  rw [Finset.sum_insert ha, residue_factorization_add hu P, ih, Finset.sum_insert ha]

private theorem residue_laurent_expansion_1 (P : PadicComplexValuation k F) (s : Finset ℕ) (a : ℕ → k) (e : ℕ → ℤ) {r : F}
    (hr : P.1 r ≤ 1) :
    exists_surjective_residue_map_1 k P.u P (∑ j ∈ s, algebraMap k F (a j) * P.u ^ e j + r) =
      ∑ j ∈ s, a j * if e j = -1 then 1 else 0 := by
  have hu := padic_complex_valuation_bound (k := k) P
  rw [residue_factorization_add hu P, residue_sum_1 P,
    residue_eq_zero_of_derivative_bound hu P (by rwa [rat_func_derivation_self_1 hu, mul_one]), add_zero]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [residue_map_mul_constant hu P, residue_uniformizer_zpow]

private theorem analytic_bidisc_bound (P : PadicComplexValuation k F) {f : F} (hf : P.1 f ≤ 1) (n : ℕ) :
    ∃ (a : ℕ → k) (r : F), P.1 r ≤ 1 ∧
      f = ∑ j ∈ Finset.range n, algebraMap k F (a j) * P.u ^ j + P.u ^ n * r := by
  induction n with
  | zero => exact ⟨0, f, hf, by simp⟩
  | succ n ih =>
    obtain ⟨a, r, hr, hfr⟩ := ih
    obtain ⟨b, g, hg, h_loc_21209⟩ := exists_residue_add_uniformizer_mul P hr
    refine ⟨fun j => if j < n then a j else b, g, hg, ?_⟩
    have hs : ∑ j ∈ Finset.range n, algebraMap k F (if j < n then a j else b) * P.u ^ j =
        ∑ j ∈ Finset.range n, algebraMap k F (a j) * P.u ^ j :=
      Finset.sum_congr rfl fun j hj => by rw [ite_eq_left (Finset.mem_range.1 hj)]
    show f = ∑ j ∈ Finset.range (n + 1), algebraMap k F (if j < n then a j else b) * P.u ^ j +
      P.u ^ (n + 1) * g
    rw [Finset.sum_range_succ, ite_eq_right (lt_irrefl n), hs, hfr, h_loc_21209]
    ring

private theorem exists_principal_part (P : PadicComplexValuation k F) (c : F) :
    ∃ (N : ℕ) (a : ℕ → k) (r : F), P.1 r ≤ 1 ∧
      c = ∑ j ∈ Finset.range N, algebraMap k F (a j) * P.u ^ ((j : ℤ) - N) + r := by
  have u0 := P.uniformizer_spec.2.2
  have hf : P.1 (c * P.u ^ (-P.valuation_pow_degree_le_of_total_degree_le c).toNat) ≤ 1 := by
    rcases eq_or_ne c 0 with rfl | hc
    · simp
    rw [← P.valuation_exponent_nonneg, P.valuation_exponent_mul hc (pow_ne_zero _ u0), ← zpow_natCast, P.valuation_exponent_zpow_1,
      P.uniformizer_spec.2.1]
    omega
  obtain ⟨a, r, hr, he⟩ := analytic_bidisc_bound P hf (-P.valuation_pow_degree_le_of_total_degree_le c).toNat
  refine ⟨(-P.valuation_pow_degree_le_of_total_degree_le c).toNat, a, r, hr, ?_⟩
  apply mul_right_cancel₀ (pow_ne_zero (-P.valuation_pow_degree_le_of_total_degree_le c).toNat u0)
  rw [he, add_mul, Finset.sum_mul, mul_comm r]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [mul_assoc, ← zpow_natCast P.u (-P.valuation_pow_degree_le_of_total_degree_le c).toNat, ← zpow_add₀ u0, sub_add_cancel,
    zpow_natCast]

private theorem residue_frobenius_mul (P : PadicComplexValuation k F) (c : F) {i : ℕ} (hi : i < p) :
    exists_surjective_residue_map_1 k P.u P (c ^ p * P.u ^ i) = if i = p - 1 then exists_surjective_residue_map_1 k P.u P c ^ p else 0 := by
  have : CharP k p := ((algebraMap k F).charP_iff_charP p).2 inferInstance
  obtain ⟨N, a, r, hr, rfl⟩ := exists_principal_part P c
  have u0 := P.uniformizer_spec.2.2
  have hu1 : P.1 P.u ≤ 1 := (P.valuation_exponent_nonneg _).1 (by rw [P.uniformizer_spec.2.1]; norm_num)
  have hr' : P.1 (r ^ p * P.u ^ i) ≤ 1 := by
    rw [map_mul, map_pow, map_pow]
    exact mul_le_one' (pow_le_one' hr _) (pow_le_one' hu1 _)
  have parabolic_lie_automorphism_exp_of_nilpotent_ad : (∑ j ∈ Finset.range N, algebraMap k F (a j) * P.u ^ ((j : ℤ) - N) + r) ^ p *
      P.u ^ i = ∑ j ∈ Finset.range N, algebraMap k F (a j ^ p) *
        P.u ^ ((p : ℤ) * ((j : ℤ) - N) + (i : ℤ)) + r ^ p * P.u ^ i := by
    rw [add_pow_char, sum_pow_char, add_mul, Finset.sum_mul]
    congr 1
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [mul_pow, ← map_pow, mul_comm (p : ℤ), zpow_add₀ u0, zpow_mul, mul_assoc]
    simp only [zpow_natCast]
  rw [parabolic_lie_automorphism_exp_of_nilpotent_ad, residue_laurent_expansion_1 P _ _ (fun j => (p : ℤ) * ((j : ℤ) - N) + (i : ℤ)) hr',
    residue_laurent_expansion_1 P _ _ (fun j => (j : ℤ) - N) hr]
  split_ifs with hip
  · subst hip
    rw [sum_pow_char]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hiff := mul_add_eq_neg_one_iff p (m := (j : ℤ) - N) hi
    simp only [and_true] at hiff
    rw [mul_pow]
    by_cases hj : (j : ℤ) - N = -1
    · rw [ite_eq_left (hiff.2 hj), ite_eq_left hj, one_pow]
    · rw [ite_eq_right (mt hiff.1 hj), ite_eq_right hj, zero_pow (Fact.out : p.Prime).ne_zero]
  · refine Finset.sum_eq_zero fun j _ => ?_
    rw [ite_eq_right fun h => hip ((mul_add_eq_neg_one_iff p hi).1 h).2, mul_zero]

private theorem residue_shift_pow (P : PadicComplexValuation k F) (g : F) :
    exists_surjective_residue_map_1 k P.u P (field_shift p P.u g) ^ p = exists_surjective_residue_map_1 k P.u P g := by
  have hu := padic_complex_valuation_bound (k := k) P
  have e := frobenius_expansion p hu g
  conv_rhs => rw [e]
  rw [residue_sum_1 P,
    Finset.sum_eq_single ⟨p - 1, Nat.sub_lt (Fact.out : p.Prime).pos one_pos⟩]
  · rw [residue_frobenius_mul p P _ (Fin.is_lt _), ite_eq_left rfl]
    rfl
  · intro i _ hi
    rw [residue_frobenius_mul p P _ i.2, ite_eq_right fun h => hi (Fin.ext h)]
  · intro h
    exact absurd (Finset.mem_univ _) h

theorem residue_shift_pow_prime (hx : valuation_tuple_condition k x) (P : PadicComplexValuation k F) (h : F) :
    exists_surjective_residue_map_1 k x P (field_shift p x h) ^ p = exists_surjective_residue_map_1 k x P h := by
  have hu := padic_complex_valuation_bound (k := k) P
  have homogeneous_component_eq_self_1 : ∀ y, exists_surjective_residue_map_1 k P.u P y = padic_scalar_value P y := fun y => by
    rw [exists_surjective_residue_map_1, rat_func_derivation_self_1 hu, mul_one]
  have := residue_shift_pow p P (h * rat_func_derivation k P.u x)
  rw [field_shift_change_variable p hu hx h, homogeneous_component_eq_self_1, homogeneous_component_eq_self_1] at this
  exact this

end IntermediateFieldArithmetic
