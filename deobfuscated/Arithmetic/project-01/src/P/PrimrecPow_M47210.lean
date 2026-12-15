module
public import P.Bounded_M57040
public import P.GaussianLeGeometric_M35354
public import Mathlib.Computability.Partrec

@[expose] public section

namespace w_arith.AbelianHeights_1.RankOneRootRelations

variable {α : Type} [Primcodable α] {g M r k H E C δ : α → ℕ}

private theorem primrec_pow : Primrec₂ ((· ^ ·) : ℕ → ℕ → ℕ) :=
  Primrec₂.unpaired'.1 Nat.Primrec.pow

private theorem primrec_factorial_1 : Primrec Nat.factorial := by
  have hf : Primrec₂ fun n a : ℕ => (n + 1) * a :=
    Primrec.nat_mul.comp (Primrec.nat_add.comp .fst (.const 1)) .snd
  refine (Primrec.nat_rec₁ 1 hf).of_eq fun n => ?_
  induction n with
  | zero => rfl
  | succ n ih => rw [Nat.factorial_succ, ← ih]

private theorem primrec_genus_matrix_size : Primrec genus_matrix_size := by
  have h1 : Primrec fun g : ℕ => 2 * (g + 1) ^ 2 * 4 ^ g :=
    Primrec.nat_mul.comp (Primrec.nat_mul.comp (.const 2)
      (primrec_pow.comp (Primrec.nat_add.comp .id (.const 1)) (.const 2))) (primrec_pow.comp (.const 4) .id)
  have h2 : Primrec fun g : ℕ => 2 + 2 * g ^ 2 * 2 ^ g :=
    Primrec.nat_add.comp (.const 2) (Primrec.nat_mul.comp
      (Primrec.nat_mul.comp (.const 2) (primrec_pow.comp .id (.const 2))) (primrec_pow.comp (.const 2) .id))
  exact Primrec.nat_mul.comp h1 (Primrec.nat_add.comp (primrec_pow.comp h2 .id) (.const 1))

private theorem primrec_sum_range_2 {f : α → ℕ → ℕ} (hf : Primrec₂ f) :
    Primrec₂ fun a n => ∑ i ∈ Finset.range n, f a i := by
  have hg : Primrec₂ fun (a : α) (p : ℕ × ℕ) => p.2 + f a p.1 :=
    Primrec.nat_add.comp (Primrec.snd.comp .snd) (hf.comp .fst (Primrec.fst.comp .snd))
  refine (Primrec.nat_rec (.const 0) hg).of_eq fun a n => ?_
  induction n with
  | zero => rfl
  | succ n ih => rw [Finset.sum_range_succ, ← ih]

private theorem primrec_lattice_pair_comparison (hg : Primrec g) : Primrec fun a => lattice_pair_comparison (g a) :=
  Primrec.nat_div.comp (Primrec.nat_mul.comp hg (Primrec.nat_add.comp hg (.const 1))) (.const 2)

private theorem primrec_eight_mul_sq (hM : Primrec M) : Primrec fun a => 8 * M a ^ 2 :=
  Primrec.nat_mul.comp (.const 8) (primrec_pow.comp hM (.const 2))

private theorem primrec_polynomial_parameter (hg : Primrec g) (hM : Primrec M) :
    Primrec fun a => bombieri_lang_height_bound_8 (g a) (M a) := by
  have hp : Primrec fun a => M a ^ (2 * g a) := primrec_pow.comp hM (Primrec.nat_mul.comp (.const 2) hg)
  exact Primrec.nat_mul.comp (Primrec.nat_mul.comp (primrec_factorial_1.comp hp)
    (primrec_pow.comp (primrec_eight_mul_sq hM) hp)) (primrec_pow.comp (primrec_eight_mul_sq hM) (.const 2))

private theorem primrec_height_parameter_bound (hg : Primrec g) (hM : Primrec M) (hr : Primrec r) (hk : Primrec k)
    (hC : Primrec C) : Primrec fun a => height_parameter_bound_1 (g a) (M a) (r a) (k a) (C a) :=
  Primrec.nat_mul.comp (Primrec.nat_mul.comp (Primrec.nat_mul.comp (.const 2) (primrec_polynomial_parameter hg hM))
    (primrec_eight_mul_sq hM)) (primrec_pow.comp (Primrec.nat_mul.comp (Primrec.nat_mul.comp
      (Primrec.nat_mul.comp (.const 3) hC) hk) hr) (primrec_lattice_pair_comparison hg))

private theorem primrec_polynomial_degree (hg : Primrec g) (hM : Primrec M) (hr : Primrec r) (hk : Primrec k)
    (hC : Primrec C) : Primrec fun a => height_parameter_bound (g a) (M a) (r a) (k a) (C a) :=
  Primrec.nat_mul.comp (Primrec.nat_mul.comp hr hk)
    (Primrec.nat_sub.comp (primrec_height_parameter_bound hg hM hr hk hC) (.const 1))

private theorem primrec_polynomial_degree_bound_2 (hg : Primrec g) (hM : Primrec M) (hr : Primrec r) (hk : Primrec k)
    (hH : Primrec H) (hE : Primrec E) (hC : Primrec C) :
    Primrec fun a => lattice_pair_height_parameter_bound (g a) (M a) (r a) (k a) (H a) (E a) (C a) := by
  have hD := primrec_lattice_pair_comparison hg
  have hW := primrec_polynomial_degree hg hM hr hk hC
  have h1 : Primrec fun a => 2 ^ (lattice_pair_comparison (g a) * r a) :=
    primrec_pow.comp (.const 2) (Primrec.nat_mul.comp hD hr)
  have h2 : Primrec fun a => (2 ^ lattice_pair_comparison (g a) * H a) ^ height_parameter_bound (g a) (M a) (r a) (k a) (C a) :=
    primrec_pow.comp (Primrec.nat_mul.comp (primrec_pow.comp (.const 2) hD) hH) hW
  have h3 : Primrec fun a => (C a * (height_parameter_bound (g a) (M a) (r a) (k a) (C a) + 1) + 1) ^
      ((E a + lattice_pair_comparison (g a)) * height_parameter_bound (g a) (M a) (r a) (k a) (C a) + lattice_pair_comparison (g a) * r a) :=
    primrec_pow.comp (Primrec.nat_add.comp (Primrec.nat_mul.comp hC (Primrec.nat_add.comp hW (.const 1)))
      (.const 1)) (Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.nat_add.comp hE hD) hW)
        (Primrec.nat_mul.comp hD hr))
  exact Primrec.nat_mul.comp (Primrec.nat_mul.comp h1 h2) h3

private theorem primrec_polynomial_height_bound (hg : Primrec g) (hM : Primrec M) (hr : Primrec r) (hk : Primrec k)
    (hH : Primrec H) (hE : Primrec E) (hC : Primrec C) :
    Primrec fun a => absolute_value_ackermann_bound (g a) (M a) (r a) (k a) (H a) (E a) (C a) := by
  have hS : Primrec fun a => height_parameter_bound_1 (g a) (M a) (r a) (k a) (C a) ^ (r a - 1) :=
    primrec_pow.comp (primrec_height_parameter_bound hg hM hr hk hC) (Primrec.nat_sub.comp hr (.const 1))
  exact Primrec.nat_mul.comp (Primrec.nat_mul.comp hS hS)
    (Primrec.nat_add.comp (primrec_polynomial_degree_bound_2 hg hM hr hk hH hE hC) (.const 1))

private theorem primrec_polynomial_complexity_1 (hg : Primrec g) (hM : Primrec M) (hk : Primrec k) (hH : Primrec H)
    (hE : Primrec E) (hC : Primrec C) (hδ : Primrec δ) :
    Primrec fun a => polynomial_complexity_bound_of_functions (g a) (M a) (k a) (H a) (E a) (C a) (δ a) := by
  have hr : Primrec fun a => lattice_pair_comparison (g a) + 2 := Primrec.nat_add.comp (primrec_lattice_pair_comparison hg) (.const 2)
  have hW := primrec_polynomial_degree hg hM hr hk hC
  exact Primrec.nat_add.comp hW
    (Primrec.nat_mul.comp (primrec_polynomial_height_bound hg hM hr hk hH hE hC) (primrec_pow.comp hδ hW))

private theorem primrec_polynomial_encoding_3 : Primrec height_exponent :=
  Primrec.nat_add.comp (Primrec.nat_add.comp (primrec_lattice_pair_comparison .id) (.const 1))
    (Primrec.nat_mul.comp (.const 2) (Primrec.nat_add.comp .id (.const 1)))

private theorem primrec_polynomial_encoding_2 : Primrec bombieri_height_bound :=
  Primrec.nat_mul.comp (Primrec.nat_add.comp (primrec_lattice_pair_comparison .id) (.const 1))
    (Primrec.nat_add.comp (Primrec.nat_add.comp (Primrec.nat_mul.comp (.const 2) primrec_polynomial_encoding_3)
      (Primrec.nat_mul.comp (.const 2) (primrec_lattice_pair_comparison .id))) (.const 4))

private theorem primrec_polynomial_size : Primrec genus_height_cutoff :=
  Primrec.nat_mul.comp (primrec_factorial_1.comp (Primrec.nat_add.comp (primrec_lattice_pair_comparison .id) (.const 1)))
    (primrec_pow.comp (.const 2) (Primrec.nat_mul.comp
      (Primrec.nat_add.comp (Primrec.nat_add.comp (primrec_lattice_pair_comparison .id) .id) (.const 1))
      (Primrec.nat_add.comp (Primrec.nat_add.comp (Primrec.nat_mul.comp (.const 2) primrec_polynomial_encoding_3)
        (Primrec.nat_mul.comp (.const 2) (primrec_lattice_pair_comparison .id))) (.const 4))))

private theorem primrec_polynomial_growth : Primrec bombieri_dimension_constant :=
  Primrec.nat_mul.comp (Primrec.nat_add.comp (primrec_lattice_pair_comparison .id) (.const 1))
    (Primrec.nat_add.comp (Primrec.nat_mul.comp (.const 2) .id) (.const 4))

private theorem primrec_polynomial_estimate : Primrec genus_degree_cutoff :=
  Primrec.nat_mul.comp primrec_factorial_1 (primrec_pow.comp (.const 2) (Primrec.nat_mul.comp
    (Primrec.nat_add.comp (Primrec.nat_add.comp (primrec_lattice_pair_comparison .id) .id) (.const 1))
    (Primrec.nat_add.comp (Primrec.nat_mul.comp (.const 2) .id) (.const 4))))

private theorem primrec_matrix_differential_bound : Primrec₂ matrix_differential_bound := by
  have hD : Primrec fun p : ℕ × ℕ => genus_matrix_size p.1 ^ 2 :=
    primrec_pow.comp (primrec_genus_matrix_size.comp .fst) (.const 2)
  have h1 : Primrec fun p : ℕ × ℕ => 1 + 2 * p.2 ^ (2 * p.1) * (2 + 2 * genus_matrix_size p.1 ^ 2) ^ p.1 :=
    Primrec.nat_add.comp (.const 1) (Primrec.nat_mul.comp (Primrec.nat_mul.comp (.const 2)
      (primrec_pow.comp .snd (Primrec.nat_mul.comp (.const 2) .fst)))
      (primrec_pow.comp (Primrec.nat_add.comp (.const 2) (Primrec.nat_mul.comp (.const 2) hD)) .fst))
  exact Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.nat_mul.comp h1
    (primrec_pow.comp .snd (.const 2))) hD) (.const 1)

private theorem primrec_quadratic_growth : Primrec₂ (quadratic_growth_sequence matrix_differential_bound) := by
  have hg : Primrec fun p : ℕ × ℕ => p.1 := .fst
  have hM : Primrec fun p : ℕ × ℕ => p.2 := .snd
  have hC : Primrec fun p : ℕ × ℕ => max 1 (matrix_differential_bound p.1 p.2) :=
    Primrec.nat_max.comp (.const 1) primrec_matrix_differential_bound
  have hg' : Primrec fun p : ℕ × ℕ => p.1 + 1 := Primrec.nat_add.comp hg (.const 1)
  have hC' : Primrec fun p : ℕ × ℕ => max 1 (matrix_differential_bound (p.1 + 1) p.2) :=
    Primrec.nat_max.comp (.const 1) (primrec_matrix_differential_bound.comp hg' hM)
  have hD := primrec_lattice_pair_comparison hg
  exact Primrec.nat_add.comp (Primrec.nat_add.comp (Primrec.nat_add.comp
    (primrec_polynomial_complexity_1 hg hM (.const 1) (primrec_pow.comp (.const 2) hg) (.const 0) hC (.const 1))
    (primrec_polynomial_complexity_1 hg hM (primrec_polynomial_encoding_3.comp hg) (primrec_polynomial_size.comp hg) (primrec_polynomial_encoding_2.comp hg) hC
      (primrec_pow.comp hM (Primrec.nat_mul.comp (.const 2) hD))))
    (primrec_polynomial_complexity_1 hg hM (Primrec.nat_add.comp hg (.const 2)) (primrec_polynomial_estimate.comp hg) (primrec_polynomial_growth.comp hg)
      hC (primrec_pow.comp hM hg)))
    (primrec_polynomial_complexity_1 hg' hM (.const 1) (primrec_pow.comp (.const 2) hg') (.const 0) hC' (.const 1))

theorem computable_matrix_bound_finset : Computable (height_slope_bound matrix_differential_bound) := by
  have h : Primrec₂ fun t g : ℕ => ∑ M ∈ Finset.range (t + 1), quadratic_growth_sequence matrix_differential_bound g M :=
    (primrec_sum_range_2 primrec_quadratic_growth).comp .snd (Primrec.nat_add.comp .fst (.const 1))
  exact ((primrec_sum_range_2 h).comp .id (Primrec.nat_add.comp .id (.const 2))).to_comp

end w_arith.AbelianHeights_1.RankOneRootRelations
