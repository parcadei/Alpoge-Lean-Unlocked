import P.PadicComplexValuation_M64480

set_option autoImplicit false
namespace PolynomialMatrix_4

theorem multilinear_map_list_sum (k x : ℕ) : exists_ring_maps_with_nilpotent_images k x = LinearApproximation.exists_ring_maps_with_nilpotent_images k x := by
  induction k with
  | zero => rfl
  | succ k ih => rw [exists_ring_maps_with_nilpotent_images, LinearApproximation.exists_ring_maps_with_nilpotent_images, ih]
theorem refinement_succ_eq_mul (k x : ℕ) : exists_ring_maps_with_nilpotent_images (k + 1) x = 2 ^ exists_ring_maps_with_nilpotent_images k x := rfl
theorem map_polynomial_map (a b x : ℕ) : exists_ring_maps_with_nilpotent_images a (exists_ring_maps_with_nilpotent_images b x) = exists_ring_maps_with_nilpotent_images (a + b) x := by
  induction a with
  | zero => rw [Nat.zero_add]; rfl
  | succ a ih => rw [refinement_succ_eq_mul, ih, Nat.add_right_comm, refinement_succ_eq_mul]
theorem refinement_mono_left {a b : ℕ} (h : a ≤ b) (x : ℕ) : exists_ring_maps_with_nilpotent_images a x ≤ exists_ring_maps_with_nilpotent_images b x :=
  monotone_nat_of_le_succ (f := fun k => exists_ring_maps_with_nilpotent_images k x) (fun _ => Nat.lt_two_pow_self.le) h
theorem term_le_fibre_bound (k x : ℕ) : x ≤ exists_ring_maps_with_nilpotent_images k x := refinement_mono_left (Nat.zero_le k) x
theorem matrix_diff_mono (k : ℕ) {x y : ℕ} (h : x ≤ y) : exists_ring_maps_with_nilpotent_images k x ≤ exists_ring_maps_with_nilpotent_images k y := by
  induction k with
  | zero => exact h
  | succ k ih => exact Nat.pow_le_pow_right two_pos ih
theorem growth_succ_1 (k R : ℕ) : E (k + 1) R = exists_ring_maps_with_nilpotent_images (E k R) (E k R) := rfl
theorem initial_exponent (R : ℕ) : E 0 R = R := rfl
theorem exp_iterate_add (a b R : ℕ) : E a (E b R) = E (a + b) R := by
  induction a with
  | zero => rw [Nat.zero_add]; rfl
  | succ a ih => rw [growth_succ_1, ih, Nat.add_right_comm, growth_succ_1]
theorem exp_bound_mono {a b : ℕ} (h : a ≤ b) (R : ℕ) : E a R ≤ E b R :=
  monotone_nat_of_le_succ (f := fun k => E k R) (fun _ => term_le_fibre_bound _ _) h
theorem le_expansion (k R : ℕ) : R ≤ E k R := exp_bound_mono (Nat.zero_le k) R
theorem bound_mono_right (k : ℕ) {R R' : ℕ} (h : R ≤ R') : E k R ≤ E k R' := by
  induction k with
  | zero => exact h
  | succ k ih => exact (refinement_mono_left ih _).trans (matrix_diff_mono _ ih)
theorem ContainsSpecialLinear_1.mono {R R' : ℕ} (h : ContainsSpecialLinear_1 R) (h' : R ≤ R') : ContainsSpecialLinear_1 R' := le_trans h h'
theorem ContainsSpecialLinear_1.E {R : ℕ} (h : ContainsSpecialLinear_1 R) (k : ℕ) : ContainsSpecialLinear_1 (E k R) := h.mono (le_expansion k R)
theorem up {a j k R : ℕ} (h : a ≤ E j R) (hjk : j ≤ k := by norm_num) : a ≤ E k R := h.trans (exp_bound_mono hjk R)
theorem exists_alg_hom_of_relations {a R : ℕ} (k : ℕ) (h : a ≤ R) : a ≤ E k R := h.trans (le_expansion k R)
theorem le_exp_bound_of_le {x : ℝ} {j k R : ℕ} (h : x ≤ E j R) (hjk : j ≤ k := by norm_num) : x ≤ E k R :=
  h.trans (Nat.cast_le.2 (exp_bound_mono hjk R))
theorem le_iterated_bound {x : ℝ} {R : ℕ} (k : ℕ) (h : x ≤ R) : x ≤ E k R := h.trans (Nat.cast_le.2 (le_expansion k R))

def Le (j R a : ℕ) : Prop := ContainsSpecialLinear_1 R → a ≤ exists_ring_maps_with_nilpotent_images j R
theorem reduced_gram_coordinate_bound {x : ℕ} (h : ContainsSpecialLinear_1 x) : x * x ≤ 2 ^ x := by
  have h4 : 4 ≤ x := le_trans (by norm_num) h
  clear h
  induction x, h4 using Nat.le_induction with
  | base => norm_num
  | succ n hn ih => rw [pow_succ]; nlinarith
theorem ContainsSpecialLinear_1.exists_ring_maps_with_nilpotent_images {R : ℕ} (h : ContainsSpecialLinear_1 R) (j : ℕ) : ContainsSpecialLinear_1 (exists_ring_maps_with_nilpotent_images j R) := h.mono (term_le_fibre_bound j R)
namespace Le
variable {j R a b : ℕ}
theorem measure_singleton_eq_zero (h : a ≤ R) : Le j R a := fun _ => h.trans (term_le_fibre_bound j R)
theorem exists_exponential_counting_parameters (h : a ≤ 65536 := by norm_num) : Le j R a := fun hR => (h.trans hR).trans (term_le_fibre_bound j R)
theorem bounded_projection_nat_cast (h : a ≤ 65536) : Le j R a := exists_exponential_counting_parameters h
theorem hei_100 (h : a ≤ b) (hb : Le j R b) : Le j R a := fun hR => h.trans (hb hR)
theorem mono {k : ℕ} (h : Le j R a) (hjk : j ≤ k := by norm_num) : Le k R a := fun hR => (h hR).trans (refinement_mono_left hjk R)
theorem mul (ha : Le j R a) (hb : Le j R b) : Le (j + 1) R (a * b) := fun hR =>
  (Nat.mul_le_mul (ha hR) (hb hR)).trans (reduced_gram_coordinate_bound (hR.exists_ring_maps_with_nilpotent_images j))
theorem add (ha : Le j R a) (hb : Le j R b) : Le (j + 1) R (a + b) := fun hR => by
  have h1 := ha hR; have h2 := hb hR; have h3 := reduced_gram_coordinate_bound (hR.exists_ring_maps_with_nilpotent_images j); have h4 : 65536 ≤ exists_ring_maps_with_nilpotent_images j R := hR.exists_ring_maps_with_nilpotent_images j
  rw [refinement_succ_eq_mul]; nlinarith
theorem pow (ha : Le j R a) (hb : Le j R b) : Le (j + 2) R (a ^ b) := fun hR => by
  calc a ^ b ≤ (2 ^ exists_ring_maps_with_nilpotent_images j R) ^ b := Nat.pow_le_pow_left ((ha hR).trans Nat.lt_two_pow_self.le) b
    _ = 2 ^ (exists_ring_maps_with_nilpotent_images j R * b) := (pow_mul _ _ _).symm
    _ ≤ 2 ^ exists_ring_maps_with_nilpotent_images (j + 1) R := Nat.pow_le_pow_right two_pos ((Nat.mul_le_mul_left _ (hb hR)).trans (reduced_gram_coordinate_bound (hR.exists_ring_maps_with_nilpotent_images j)))
theorem norm_group_error_le (ha : Le j R a) : Le (j + 2) R a.factorial := (ha.pow ha).hei_100 a.factorial_le_pow
theorem max (ha : Le j R a) (hb : Le j R b) : Le j R (max a b) := fun hR => max_le (ha hR) (hb hR)
theorem fg_adjoin_and_is_transcendence_basis (ha : Le j R a) : Le j R (a - b) := ha.hei_100 (Nat.sub_le _ _)
theorem pol_100 {ι : Type} {s : Finset ι} {f : ι → ℕ} (hs : Le j R s.card) (hf : ∀ i ∈ s, Le j R (f i)) :
    Le (j + 1) R (∑ i ∈ s, f i) := fun hR =>
  (Finset.sum_le_card_nsmul s f _ fun i hi => hf i hi hR).trans
    ((Nat.mul_le_mul_right _ (hs hR)).trans (reduced_gram_coordinate_bound (hR.exists_ring_maps_with_nilpotent_images j)))
end Le
theorem con_101 {k R a : ℕ} (hR : ContainsSpecialLinear_1 R) (h : Le 99 (E k R) a) : a ≤ E (k + 1) R :=
  (h (hR.E k)).trans (refinement_mono_left (le_trans (by norm_num) (hR.E k)) _)
theorem valuation_comparison_of_relations {R a : ℕ} (hR : ContainsSpecialLinear_1 R) (h : Le 99 R a) : a ≤ E 1 R := con_101 (k := 0) hR h
theorem iterated_finite_family_bound {R n : ℕ} (hR : ContainsSpecialLinear_1 R) (hn : n ≤ R) : exists_ring_maps_with_nilpotent_images (99 * n) R ≤ E 2 R :=
  (refinement_mono_left (valuation_comparison_of_relations hR ((Le.mul Le.exists_exponential_counting_parameters (Le.measure_singleton_eq_zero hn) : Le 1 R _).mono)) R).trans (matrix_diff_mono _ (le_expansion 1 R))

def abs_le_iterate (j R : ℕ) (x : ℝ) : Prop := ∃ a : ℕ, |x| ≤ a ∧ Le j R a
namespace abs_le_iterate
variable {j R b : ℕ} {x y : ℝ}
theorem measure_singleton_eq_zero (h0 : 0 ≤ x) (h : x ≤ R) : abs_le_iterate j R x := ⟨R, by rwa [abs_of_nonneg h0], Le.measure_singleton_eq_zero le_rfl⟩
theorem exists_exponential_counting_parameters (h : |x| ≤ 65536 := by norm_num) : abs_le_iterate j R x := ⟨65536, by exact_mod_cast h, Le.exists_exponential_counting_parameters⟩
theorem derivation_valuation_bound_mono (h : Le j R b) : abs_le_iterate j R b := ⟨b, (Nat.abs_cast b).le, h⟩
theorem hei_100 (h : |x| ≤ |y|) (hy : abs_le_iterate j R y) : abs_le_iterate j R x := let ⟨a, h1, h2⟩ := hy; ⟨a, h.trans h1, h2⟩
theorem mono {k : ℕ} (h : abs_le_iterate j R x) (hjk : j ≤ k := by norm_num) : abs_le_iterate k R x :=
  let ⟨a, h1, h2⟩ := h; ⟨a, h1, h2.mono hjk⟩
theorem add (hx : abs_le_iterate j R x) (hy : abs_le_iterate j R y) : abs_le_iterate (j + 1) R (x + y) :=
  let ⟨a, h1, h2⟩ := hx; let ⟨b, h3, h4⟩ := hy
  ⟨a + b, (abs_add_le _ _).trans (by push_cast; linarith), h2.add h4⟩
theorem mul (hx : abs_le_iterate j R x) (hy : abs_le_iterate j R y) : abs_le_iterate (j + 1) R (x * y) :=
  let ⟨a, h1, h2⟩ := hx; let ⟨b, h3, h4⟩ := hy
  ⟨a * b, by rw [abs_mul]; push_cast; gcongr, h2.mul h4⟩
theorem pow (hx : abs_le_iterate j R x) (hb : Le j R b) : abs_le_iterate (j + 2) R (x ^ b) :=
  let ⟨a, h1, h2⟩ := hx
  ⟨a ^ b, by rw [abs_pow]; push_cast; gcongr, h2.pow hb⟩
theorem max (hx : abs_le_iterate j R x) (hy : abs_le_iterate j R y) : abs_le_iterate j R (max x y) := by
  rcases max_choice x y with h | h <;> rwa [h]
theorem valuation_lifting_of_independent_triple (hx : abs_le_iterate j R x) : abs_le_iterate j R |x| := hx.hei_100 (abs_abs x).le
theorem exp (hx : abs_le_iterate j R x) : abs_le_iterate (j + 2) R (Real.exp x) :=
  let ⟨a, h1, h2⟩ := hx
  ⟨3 ^ a, by
    rw [Real.abs_exp]; push_cast
    calc Real.exp x ≤ Real.exp (a * 1) := Real.exp_le_exp.2 (by rw [mul_one]; exact (le_abs_self x).trans h1)
      _ = Real.exp 1 ^ a := Real.exp_nat_mul 1 a
      _ ≤ 3 ^ a := by gcongr; exact (Real.exp_one_lt_d9.trans (by norm_num)).le, Le.pow Le.exists_exponential_counting_parameters h2⟩
theorem bounded_sum_nat_ceil (hx : abs_le_iterate j R x) : Le j R ⌈x⌉₊ :=
  let ⟨_, h1, h2⟩ := hx; h2.hei_100 (Nat.ceil_le.2 ((le_abs_self x).trans h1))
end abs_le_iterate
theorem le_succ_iterate_of_abs_le {k R : ℕ} {x : ℝ} (hR : ContainsSpecialLinear_1 R) (h : abs_le_iterate 99 (E k R) x) : x ≤ E (k + 1) R :=
  let ⟨_, h1, h2⟩ := h; ((le_abs_self x).trans h1).trans (Nat.cast_le.2 (con_101 hR h2))

example {R a b : ℕ} (hR : ContainsSpecialLinear_1 R) (ha : a ≤ R) (hb : b ≤ E 3 R) : (a + 2) ^ b * b.factorial + 7 ≤ E 5 R := by
  have ha := exists_alg_hom_of_relations 4 ha
  have hb : b ≤ E 4 R := up hb
  refine con_101 hR ?_
  repeat' first | exact Le.measure_singleton_eq_zero ha | exact Le.measure_singleton_eq_zero hb | (apply Le.bounded_projection_nat_cast; decide) | apply Le.add | apply Le.mul | apply Le.pow | apply Le.norm_group_error_le

theorem Num_100.exi_138 {g M b : ℕ} (h : Num_100 g M b) : ContainsSpecialLinear_1 b :=
  le_trans (le_trans (show 65536 ≤ exists_ring_maps_with_nilpotent_images 2 4 from le_rfl) ((matrix_diff_mono 2 (by omega)).trans (refinement_mono_left (by norm_num) _)))
    (h.low.trans h.le.1)
theorem Num_100.standard_growth_le {g M b : ℕ} (h : Num_100 g M b) : g ≤ b :=
  (Nat.le_add_right g 8).trans ((term_le_fibre_bound 3 _).trans (h.low.trans h.le.1))
theorem Num_100.localized_indicator_weight_sub_eq {g M b : ℕ} (h : Num_100 g M b) : 0 < M := h.field_tower_polynomial_criterion.1

end PolynomialMatrix_4
