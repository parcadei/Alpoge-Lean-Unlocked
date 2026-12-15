module
public import P.LogHeightLinearFamily_M41196

@[expose] public section

noncomputable section
namespace w_arith.Roth_1.Subspace_1
open NumberField

theorem infinite_place_rat_int (w : InfinitePlace ℚ) (k : ℤ) : w (k : ℚ) = |(k : ℝ)| := by
  rw [← InfinitePlace.norm_embedding_eq, map_intCast, Complex.norm_intCast]

theorem sum_rat_infinite_multiplicity : ∑ v : InfinitePlace ℚ, v.mult = 1 := by
  rw [InfinitePlace.sum_mult_eq, Module.finrank_self]

theorem rat_infinite_place_mult (w : InfinitePlace ℚ) : w.mult = 1 := by
  have hle : w.mult ≤ ∑ v : InfinitePlace ℚ, v.mult :=
    Finset.single_le_sum (fun v _ => Nat.zero_le v.mult) (Finset.mem_univ w)
  have hpos : 0 < w.mult := w.mult_pos
  rw [sum_rat_infinite_multiplicity] at hle
  omega

theorem card_infinite_places_rat : Fintype.card (InfinitePlace ℚ) = 1 := by
  have hs := sum_rat_infinite_multiplicity
  simp only [rat_infinite_place_mult, Finset.sum_const, Finset.card_univ, smul_eq_mul,
    mul_one] at hs
  exact hs

theorem nonempty_infinite_place_rat : Nonempty (InfinitePlace ℚ) :=
  Fintype.card_pos_iff.mp (by rw [card_infinite_places_rat]; exact Nat.one_pos)

theorem finite_place_int_cast_le_one (v : FinitePlace ℚ) (k : ℤ) : v (k : ℚ) ≤ 1 := by
  have h := FinitePlace.norm_le_one ℚ v.maximalIdeal (k : 𝓞 ℚ)
  rw [← FinitePlace.mk_maximalIdeal v, FinitePlace.mk_apply]
  simpa using h

theorem finite_place_rat_one (v : FinitePlace ℚ) : v (1 : ℚ) = 1 := by
  rw [← FinitePlace.mk_maximalIdeal v, FinitePlace.mk_apply, map_one, norm_one]

theorem finite_norm_eq_one_of_unit_coord {n : ℕ} (v : FinitePlace ℚ) (z : Fin n → ℤ) (i₀ : Fin n)
    (h1 : z i₀ = 1) : finite_place_vector_value v (fun i => (z i : ℚ)) = 1 := by
  have : Nonempty (Fin n) := ⟨i₀⟩
  apply le_antisymm
  · exact ciSup_le fun i => finite_place_int_cast_le_one v (z i)
  · have h := le_ciSup (Set.finite_range fun i => v (z i : ℚ)).bddAbove i₀
    simp only [h1, Int.cast_one, finite_place_rat_one] at h
    exact h

theorem infinite_norm_eq_integer_vector_height {n : ℕ} (w : InfinitePlace ℚ) (z : Fin n → ℤ) :
    infiniteNorm_1 w (fun i => (z i : ℚ)) = integer_vector_height z := by
  unfold infiniteNorm_1 integer_vector_height
  simp only [infinite_place_rat_int]

theorem relative_height_eq_integer_height {n : ℕ} (z : Fin n → ℤ) (i₀ : Fin n) (h1 : z i₀ = 1) :
    relativeLogHeight_1 (fun i => (z i : ℚ)) = integer_vector_height z := by
  have hw : ∀ w : InfinitePlace ℚ, infiniteNorm_1 w (fun i => (z i : ℚ)) ^ w.mult = integer_vector_height z := fun w => by
    rw [rat_infinite_place_mult, pow_one, infinite_norm_eq_integer_vector_height]
  unfold relativeLogHeight_1
  rw [finprod_congr fun v => finite_norm_eq_one_of_unit_coord v z i₀ h1, finprod_one, mul_one,
    Finset.prod_congr rfl fun w _ => hw w, Finset.prod_const, Finset.card_univ,
    card_infinite_places_rat, pow_one]

theorem affine_height_int_of_one {n : ℕ} (z : Fin n → ℤ) (i₀ : Fin n) (h1 : z i₀ = 1) :
    affineHeight_1 (fun i => (z i : ℚ)) = Real.log (integer_vector_height z) := by
  unfold affineHeight_1
  rw [relative_height_eq_integer_height z i₀ h1, Module.finrank_self, Nat.cast_one, div_one]

theorem integer_vector_height_eq_max {n : ℕ} (z : Fin n → ℤ) (M : ℝ) (j : Fin n) (hj : |(z j : ℝ)| = M)
    (h : ∀ i, |(z i : ℝ)| ≤ M) : integer_vector_height z = M := by
  have : Nonempty (Fin n) := ⟨j⟩
  apply le_antisymm (ciSup_le h)
  rw [← hj]
  exact le_ciSup (Set.finite_range fun i => |(z i : ℝ)|).bddAbove j

theorem log_abs_discr_rat : Real.log |(discr ℚ : ℝ)| = 0 := by
  rw [NumberField.discr_rat]; simp

theorem exists_nat_log_gt (B : ℝ) : ∃ N : ℕ, 1 ≤ N ∧ B < Real.log N := by
  refine ⟨⌈Real.exp B⌉₊ + 1, by omega, ?_⟩
  have h : Real.exp B < ((⌈Real.exp B⌉₊ + 1 : ℕ) : ℝ) := by
    push_cast; linarith [Nat.le_ceil (Real.exp B)]
  have := Real.log_lt_log (Real.exp_pos B) h
  rwa [Real.log_exp] at this

def rational_matrix : Fin 3 → Fin 3 → ℚ := fun r => Pi.single r 1

theorem rational_row_dot_product (r : Fin 3) (x : Fin 3 → ℚ) : rational_matrix r ⬝ᵥ x = x r := by
  simp [rational_matrix, dotProduct, Pi.single_apply]

theorem rational_matrix_linear_independent : LinearIndependent ℚ rational_matrix := by
  convert (Pi.basisFun ℚ (Fin 3)).linearIndependent using 1
  funext r
  simp [rational_matrix]

theorem rational_matrix_frames :
    Fra_100 rational_matrix (∅ : Finset (FinitePlace ℚ)) (fun _ => id) (fun _ => id) :=
  ⟨fun _ => rational_matrix_linear_independent, fun v wed_100 => by simp at wed_100⟩

theorem rational_row_height_zero (r : Fin 3) : formHeight_1 (rational_matrix r) = 0 := by
  have e : (Fin.cons 1 (rational_matrix r) : Fin (3 + 1) → ℚ) =
      fun i => (((Fin.cons (1 : ℤ) (Pi.single r (1 : ℤ)) : Fin (3 + 1) → ℤ) i : ℤ) : ℚ) := by
    funext i
    refine Fin.cases ?_ (fun j => ?_) i
    · simp
    · by_cases h : j = r <;> simp [rational_matrix, h]
  have hb : ∀ i, |(((Fin.cons (1 : ℤ) (Pi.single r (1 : ℤ)) : Fin (3 + 1) → ℤ) i : ℤ) : ℝ)| ≤ 1 := by
    intro i
    refine Fin.cases ?_ (fun j => ?_) i
    · simp
    · by_cases h : j = r <;> simp [h]
  unfold formHeight_1
  rw [e, affine_height_int_of_one _ 0 (by simp), integer_vector_height_eq_max _ 1 0 (by simp) hb, Real.log_one]

theorem rational_matrix_list_height_zero : listHeight_1 rational_matrix = 0 := by
  unfold listHeight_1
  simp [rational_row_height_zero]

theorem rational_transfer_bound_eq_one : transfer_derivation_bounds rational_matrix (∅ : Finset (FinitePlace ℚ)) = 1 := by
  unfold transfer_derivation_bounds finite_place_finset_weight
  rw [rational_matrix_list_height_zero, log_abs_discr_rat, Finset.prod_empty, Real.log_one]
  norm_num

theorem rational_forms_height_eq_one : linear_forms_height_1 rational_matrix = 1 := by
  unfold linear_forms_height_1
  rw [rational_matrix_list_height_zero, log_abs_discr_rat]
  norm_num

theorem rational_lhs_zero_of_zero_coord (x : Fin 3 → ℚ) (hx : x 2 = 0) :
    lhs rational_matrix (∅ : Finset (FinitePlace ℚ)) (fun _ => id) (fun _ => id) x = 0 := by
  obtain ⟨w⟩ := nonempty_infinite_place_rat
  have h0 : w (0 : ℚ) = 0 := by simp
  unfold lhs
  rw [Finset.prod_empty, mul_one]
  refine Finset.prod_eq_zero (Finset.mem_univ w) (Finset.prod_eq_zero (Finset.mem_univ 2) ?_)
  simp only [id, rational_row_dot_product, hx, rat_infinite_place_mult, pow_one]
  rw [h0, zero_div]

def integer_weight_triple_1 (N : ℕ) : Fin 3 → ℤ := ![1, N, 0]

def integer_relation_vector : Fin 3 → ℤ := ![0, 0, 1]

def integer_weight_triple (N : ℕ) : Fin 3 → ℤ := ![1, N, -((N : ℤ) + 1)]

theorem integer_vector_height_eq_parameter (N : ℕ) (hN : 1 ≤ N) : integer_vector_height (integer_weight_triple_1 N) = N := by
  refine integer_vector_height_eq_max _ _ 1 (by simp [integer_weight_triple_1]) fun i => ?_
  fin_cases i <;> simp [integer_weight_triple_1, hN]

theorem integer_vector_height_eq_one : integer_vector_height integer_relation_vector = 1 := by
  refine integer_vector_height_eq_max _ _ 2 (by simp [integer_relation_vector]) fun i => ?_
  fin_cases i <;> simp [integer_relation_vector]

theorem balanced_vector_height (N : ℕ) : integer_vector_height (integer_weight_triple N) = (N : ℝ) + 1 := by
  have h0 : (0 : ℝ) ≤ (N : ℝ) + 1 := by positivity
  have hj : |((integer_weight_triple N 2 : ℤ) : ℝ)| = (N : ℝ) + 1 := by
    show |(((-((N : ℤ) + 1)) : ℤ) : ℝ)| = _
    push_cast
    rw [abs_neg, abs_of_nonneg h0]
  refine integer_vector_height_eq_max _ _ 2 hj fun i => ?_
  fin_cases i
  · simp [integer_weight_triple]
  · simp [integer_weight_triple]
  · exact hj.le

theorem exists_large_height_orthogonal_vector (t : ℕ) (B : ℝ) :
    ∃ x : Fin 3 → ℚ, x ≠ 0 ∧
      lhs rational_matrix (∅ : Finset (FinitePlace ℚ)) (fun _ => id) (fun _ => id) x ≤
        relativeLogHeight_1 x ^ (-(((3 : ℕ) : ℝ) + 1 / ((t : ℝ) + 1))) ∧
      B < affineHeight_1 x ∧ ∃ y : Fin 3 → ℚ, y ≠ 0 ∧ y ⬝ᵥ x = 0 ∧ affineHeight_1 y = 0 := by
  obtain ⟨N, hN, hB⟩ := exists_nat_log_gt B
  refine ⟨fun i => (integer_weight_triple_1 N i : ℚ), ?_, ?_, ?_, fun i => (integer_relation_vector i : ℚ), ?_, ?_, ?_⟩
  · intro h
    have := congrFun h 0
    simp [integer_weight_triple_1] at this
  · rw [rational_lhs_zero_of_zero_coord _ (by simp [integer_weight_triple_1]),
      relative_height_eq_integer_height (integer_weight_triple_1 N) 0 (by simp [integer_weight_triple_1]), integer_vector_height_eq_parameter N hN]
    positivity
  · rwa [affine_height_int_of_one (integer_weight_triple_1 N) 0 (by simp [integer_weight_triple_1]), integer_vector_height_eq_parameter N hN]
  · intro h
    have := congrFun h 2
    simp [integer_relation_vector] at this
  · simp [dotProduct, Fin.sum_univ_three, integer_weight_triple_1, integer_relation_vector]
  · rw [affine_height_int_of_one integer_relation_vector 2 (by simp [integer_relation_vector]), integer_vector_height_eq_one, Real.log_one]

theorem exists_rat_frame_small_values (t A : ℕ) :
    Module.finrank ℚ ℚ = 1 ∧
      Fra_100 rational_matrix (∅ : Finset (FinitePlace ℚ)) (fun _ => id) (fun _ => id) ∧
      ∃ x : Fin 3 → ℚ, x ≠ 0 ∧
        lhs rational_matrix (∅ : Finset (FinitePlace ℚ)) (fun _ => id) (fun _ => id) x ≤
          relativeLogHeight_1 x ^ (-(((3 : ℕ) : ℝ) + 1 / ((t : ℝ) + 1))) ∧
        (A : ℝ) * transfer_derivation_bounds rational_matrix (∅ : Finset (FinitePlace ℚ)) < affineHeight_1 x ∧
        ∃ y : Fin 3 → ℚ, y ≠ 0 ∧ y ⬝ᵥ x = 0 ∧
          affineHeight_1 y ≤ A * transfer_derivation_bounds rational_matrix (∅ : Finset (FinitePlace ℚ)) := by
  obtain ⟨x, hx, hl, hB, y, hy, hxy, hy0⟩ :=
    exists_large_height_orthogonal_vector t ((A : ℝ) * transfer_derivation_bounds rational_matrix (∅ : Finset (FinitePlace ℚ)))
  refine ⟨Module.finrank_self ℚ, rational_matrix_frames, x, hx, hl, hB, y, hy, hxy, ?_⟩
  rw [hy0, rational_transfer_bound_eq_one]
  positivity

theorem exists_int_vector_small_product (t A : ℕ) :
    Module.finrank ℚ ℚ = 1 ∧ LinearIndependent ℚ (fun i : Fin 3 => rational_matrix (id i)) ∧
      ∃ x : Fin 3 → ℤ, x ≠ 0 ∧
        ∏ i : Fin 3, ‖∑ j : Fin 3, (Rat.castHom ℂ) (rational_matrix (id i) j) * (x j : ℂ)‖ ≤
          integer_vector_height x ^ (-(1 / ((t : ℝ) + 1))) ∧
        (A : ℝ) * linear_forms_height_1 rational_matrix < Real.log (integer_vector_height x) ∧
        ∃ y : Fin 3 → ℤ, y ≠ 0 ∧ y ⬝ᵥ x = 0 ∧ Real.log (integer_vector_height y) ≤ A * linear_forms_height_1 rational_matrix := by
  obtain ⟨N, hN, hB⟩ := exists_nat_log_gt ((A : ℝ) * linear_forms_height_1 rational_matrix)
  refine ⟨Module.finrank_self ℚ, rational_matrix_linear_independent, integer_weight_triple_1 N, ?_, ?_, ?_,
    integer_relation_vector, ?_, ?_, ?_⟩
  · intro h
    have := congrFun h 0
    simp [integer_weight_triple_1] at this
  · rw [Finset.prod_eq_zero (Finset.mem_univ 2)
      (by simp [rational_matrix, Pi.single_apply, integer_weight_triple_1]),
      integer_vector_height_eq_parameter N hN]
    positivity
  · rwa [integer_vector_height_eq_parameter N hN]
  · intro h
    have := congrFun h 2
    simp [integer_relation_vector] at this
  · simp [dotProduct, Fin.sum_univ_three, integer_weight_triple_1, integer_relation_vector]
  · rw [integer_vector_height_eq_one, Real.log_one, rational_forms_height_eq_one]
    positivity

theorem balanced_vector_sum_zero (N : ℕ) : ∑ i : Fin 3, (integer_weight_triple N i : ℚ) = 0 := by
  simp [Fin.sum_univ_three, integer_weight_triple]
  ring

theorem balanced_vector_exponent_condition (N : ℕ) (hN : 1 ≤ N) :
    integer_exponent_condition (n := 2) (fun i : Fin 3 => (integer_weight_triple N i : ℚ)) := by
  have hN' : (1 : ℚ) ≤ N := by exact_mod_cast hN
  intro I eva_108 huniv
  have e : ∑ i ∈ I, (integer_weight_triple N i : ℚ) =
      ∑ i : Fin 3, if i ∈ I then (integer_weight_triple N i : ℚ) else 0 := by
    rw [Finset.sum_ite_mem, Finset.univ_inter]
  rw [e, Fin.sum_univ_three]
  by_cases h0 : (0 : Fin 3) ∈ I <;> by_cases h1 : (1 : Fin 3) ∈ I <;>
    by_cases h2 : (2 : Fin 3) ∈ I
  · exact absurd (Finset.eq_univ_of_forall fun i => by fin_cases i <;> assumption) huniv
  all_goals first
    | (obtain ⟨i, hi⟩ := eva_108; fin_cases i <;> contradiction)
    | (simp only [h0, h1, h2, ite_true, ite_false]
       simp only [integer_weight_triple, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
         Matrix.cons_val_two, Matrix.tail_cons]
       push_cast
       intro h
       linarith)

theorem exists_rat_triple_sum_zero (B : ℝ) :
    ∃ x : Fin 3 → ℚ, ∑ i, x i = 0 ∧ integer_exponent_condition (n := 2) x ∧ B < affineHeight_1 x := by
  obtain ⟨N, hN, hB⟩ := exists_nat_log_gt B
  refine ⟨fun i => (integer_weight_triple N i : ℚ), balanced_vector_sum_zero N,
    balanced_vector_exponent_condition N hN, ?_⟩
  rw [affine_height_int_of_one (integer_weight_triple N) 0 (by simp [integer_weight_triple]), balanced_vector_height N]
  exact hB.trans (Real.log_lt_log (by exact_mod_cast hN) (by linarith))


theorem exists_primitive_integer_representative {n : ℕ} (y : Fin n → ℚ) (hy : y ≠ 0) :
    ∃ (c : ℚ) (z : Fin n → ℤ), c ≠ 0 ∧ Finset.univ.gcd z = 1 ∧ y = c • fun i => (z i : ℚ) := by
  classical
  have hD : (∏ j, ((y j).den : ℚ)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun j _ => by exact_mod_cast (y j).den_ne_zero
  obtain ⟨w, hw⟩ : ∃ w : Fin n → ℤ, ∀ i, (w i : ℚ) = (∏ j, ((y j).den : ℚ)) * y i := by
    refine ⟨fun i => (y i).num * ∏ j ∈ Finset.univ.erase i, ((y j).den : ℤ), fun i => ?_⟩
    have hp : ((y i).den : ℚ) * ∏ j ∈ Finset.univ.erase i, ((y j).den : ℚ) =
        ∏ j, ((y j).den : ℚ) :=
      Finset.mul_prod_erase _ (fun j => ((y j).den : ℚ)) (Finset.mem_univ i)
    push_cast
    rw [← hp, ← Rat.mul_den_eq_num]
    ring
  obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hy
  have : Nonempty (Fin n) := ⟨i₀⟩
  obtain ⟨z, hz, hgcd⟩ := Finset.extract_gcd w Finset.univ_nonempty
  have hg : ((Finset.univ.gcd w : ℤ) : ℚ) ≠ 0 := by
    intro h0
    have h1 : w i₀ = 0 :=
      Finset.gcd_eq_zero_iff.mp (by exact_mod_cast h0) i₀ (Finset.mem_univ _)
    have h2 := hw i₀
    rw [h1, Int.cast_zero] at h2
    exact mul_ne_zero hD hi₀ h2.symm
  refine ⟨((Finset.univ.gcd w : ℤ) : ℚ) / ∏ j, ((y j).den : ℚ), z, div_ne_zero hg hD, hgcd, ?_⟩
  funext i
  have h1 := hw i
  rw [hz i (Finset.mem_univ i)] at h1
  push_cast at h1
  rw [Pi.smul_apply, smul_eq_mul, div_mul_eq_mul_div, eq_div_iff hD]
  linear_combination -h1

private theorem relative_height_eq_mul_height_1 {K : Type} [Field K] [NumberField K] {n : ℕ} (x : Fin n → K)
    (hx : x ≠ 0) : relativeLogHeight_1 x = Height.mulHeight x := by
  rw [NumberField.mulHeight_eq hx]
  rfl

theorem height_primitive_representative {n : ℕ} [Nonempty (Fin n)] (c : ℚ) (z : Fin n → ℤ) (hc : c ≠ 0)
    (hz : Finset.univ.gcd z = 1) :
    affineHeight_1 (c • fun i => (z i : ℚ)) = Real.log (((⨆ i, |z i| : ℤ)) : ℝ) := by
  have h_loc_8439 : (fun i => (z i : ℚ)) ≠ 0 := by
    intro h
    apply one_ne_zero (α := ℤ)
    rw [← hz]
    refine Finset.gcd_eq_zero_iff.mpr fun i _ => ?_
    have := congrFun h i
    simpa using this
  unfold affineHeight_1
  rw [relative_height_eq_mul_height_1 _ (smul_ne_zero hc h_loc_8439), Height.mulHeight_smul_eq_mulHeight _ hc,
    Module.finrank_self, Nat.cast_one, div_one,
    show (fun i => (z i : ℚ)) = Int.cast ∘ z from rfl, Rat.mulHeight_eq_max_abs_of_gcd_eq_one hz]

def integer_triple (N : ℕ) : Fin 3 → ℤ := ![1, N, (N : ℤ) ^ 2]

theorem bounded_radix_relation_trivial (N : ℕ) (hN : 1 ≤ N) (a b c : ℤ) (ha : |a| < N)
    (hb : |b| < N) (h : a + b * N + c * (N : ℤ) ^ 2 = 0) : a = 0 ∧ b = 0 ∧ c = 0 := by
  have lie_103 : (N : ℤ) ≠ 0 := by exact_mod_cast (by omega : N ≠ 0)
  have ha0 : a = 0 := Int.eq_zero_of_abs_lt_dvd ⟨-(b + c * N), by linear_combination h⟩ ha
  subst ha0
  have h' : b + c * N = 0 := by
    have h2 : (N : ℤ) * (b + c * N) = 0 := by linear_combination h
    exact (mul_eq_zero.mp h2).resolve_left lie_103
  have analytic_polynomial_condition_of_special_linear : b = 0 := Int.eq_zero_of_abs_lt_dvd ⟨-c, by linear_combination h'⟩ hb
  subst analytic_polynomial_condition_of_special_linear
  refine ⟨rfl, rfl, ?_⟩
  have h3 : c * N = 0 := by linear_combination h'
  exact (mul_eq_zero.mp h3).resolve_right lie_103

theorem orthogonal_vector_height_lower_bound (N : ℕ) (hN : 1 ≤ N) (y : Fin 3 → ℚ) (hy : y ≠ 0)
    (hyx : y ⬝ᵥ (fun i => (integer_triple N i : ℚ)) = 0) : Real.log N ≤ affineHeight_1 y := by
  obtain ⟨c, z, hc, hz, hyz⟩ := exists_primitive_integer_representative y hy
  subst hyz
  rw [height_primitive_representative c z hc hz]
  have hrel : z 0 + z 1 * N + z 2 * (N : ℤ) ^ 2 = 0 := by
    simp only [dotProduct, Pi.smul_apply, smul_eq_mul, Fin.sum_univ_three, integer_triple,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, Matrix.cons_val_two,
      Matrix.tail_cons] at hyx
    push_cast at hyx
    have h1 : c * (((z 0 + z 1 * N + z 2 * (N : ℤ) ^ 2 : ℤ)) : ℚ) = 0 := by
      push_cast
      linear_combination hyx
    exact_mod_cast (mul_eq_zero.mp h1).resolve_left hc
  have hM : ∀ i, |z i| ≤ ⨆ j, |z j| := fun i =>
    le_ciSup (Set.finite_range fun j => |z j|).bddAbove i
  have hNM : (N : ℤ) ≤ ⨆ j, |z j| := by
    refine not_lt.mp fun hlt => ?_
    obtain ⟨h0, h1, h2⟩ := bounded_radix_relation_trivial N hN (z 0) (z 1) (z 2)
      ((hM 0).trans_lt hlt) ((hM 1).trans_lt hlt) hrel
    have h3 : Finset.univ.gcd z = 0 :=
      Finset.gcd_eq_zero_iff.mpr fun i _ => by fin_cases i <;> assumption
    rw [hz] at h3
    exact one_ne_zero h3
  exact Real.log_le_log (by exact_mod_cast hN) (by exact_mod_cast hNM)

theorem quadratic_vector_height (N : ℕ) (hN : 1 ≤ N) : integer_vector_height (integer_triple N) = (N : ℝ) ^ 2 := by
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  have hN2 : (1 : ℝ) ≤ (N : ℝ) ^ 2 := by nlinarith
  have size_le_theta_pow : (N : ℝ) ≤ (N : ℝ) ^ 2 := by nlinarith
  have hj : |((integer_triple N 2 : ℤ) : ℝ)| = (N : ℝ) ^ 2 := by
    show |((((N : ℤ) ^ 2) : ℤ) : ℝ)| = _
    push_cast
    exact abs_of_nonneg (by positivity)
  refine integer_vector_height_eq_max _ _ 2 hj fun i => ?_
  fin_cases i
  · show |(((1 : ℤ)) : ℝ)| ≤ _
    rw [Int.cast_one, abs_one]
    exact hN2
  · show |(((N : ℤ)) : ℝ)| ≤ _
    rw [Int.cast_natCast, Nat.abs_cast]
    exact size_le_theta_pow
  · exact hj.le

theorem log_height_rational_matrix_eq_one : log_height_linear_family rational_matrix = 1 := by
  unfold log_height_linear_family
  rw [rational_matrix_list_height_zero, log_abs_discr_rat]
  norm_num

theorem exists_rat_vector_avoiding_small_hyperplanes (A : ℕ) :
    ∃ x : Fin 3 → ℚ, x ≠ 0 ∧
      (∀ y : Fin 3 → ℚ, y ≠ 0 → affineHeight_1 y ≤ A * log_height_linear_family rational_matrix → y ⬝ᵥ x ≠ 0) ∧
      (A : ℝ) * log_height_linear_family rational_matrix < affineHeight_1 x := by
  obtain ⟨N, hN, hB⟩ := exists_nat_log_gt ((A : ℝ) * log_height_linear_family rational_matrix)
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
  refine ⟨fun i => (integer_triple N i : ℚ), ?_, ?_, ?_⟩
  · intro h
    have := congrFun h 0
    simp [integer_triple] at this
  · intro y hy hyA hyx
    have := orthogonal_vector_height_lower_bound N hN y hy hyx
    linarith
  · rw [affine_height_int_of_one (integer_triple N) 0 (by simp [integer_triple]), quadratic_vector_height N hN]
    exact hB.trans_le (Real.log_le_log (by linarith) (by nlinarith))

end w_arith.Roth_1.Subspace_1
