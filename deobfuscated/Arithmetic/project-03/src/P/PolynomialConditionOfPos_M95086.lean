module
public import P.LevelCoordinateSpace_M89264
public import P.HasSumFiniteProduct_M30460

@[expose] public section

noncomputable section

namespace w_arith.AbelianHeights_1

open MvPolynomial

variable {g M : ℕ}

private def rank_index_equiv (σ : Der_100 g M ≃ Der_100 g M) :
    level_coordinate_space g M ≃ level_coordinate_space g M :=
  Equiv.sumCongr (Equiv.sumCongr σ σ) (Equiv.prodCongr σ (Equiv.refl _))

private lemma to_rank_index_apply (σ : Der_100 g M ≃ Der_100 g M)
    (x : level_coordinate_space g M) :
    to_rank_index (rank_index_equiv σ x) = σ (to_rank_index x) := by
  rcases x with (c | c) | ⟨c, j⟩ <;> rfl

private lemma rank_reindex_preserves_degree (σ : Der_100 g M ≃ Der_100 g M)
    (x : level_coordinate_space g M) : level_coordinate_flag (rank_index_equiv σ x) = level_coordinate_flag x := by
  rcases x with (c | c) | ⟨c, j⟩ <;> rfl

private lemma rank_reindex_preserves_weight (σ : Der_100 g M ≃ Der_100 g M) (f : Fin g → ℚ)
    (x : level_coordinate_space g M) :
    Sum.elim (fun _ => (1 : ℚ)) (fun p : Der_100 g M × Fin g => f p.2)
        (rank_index_equiv σ x) =
      Sum.elim (fun _ => (1 : ℚ)) (fun p : Der_100 g M × Fin g => f p.2) x := by
  rcases x with (c | c) | ⟨c, j⟩ <;> rfl

private lemma transformed_coordinate_eq_mul (τ : Matrix (Fin g) (Fin g) ℂ)
    (σ : Der_100 g M ≃ Der_100 g M) (ε : Der_100 g M → ℂ) (z : Fin g → ℂ)
    (x : level_coordinate_space g M) :
    level_coordinate_function M τ σ ε z x =
      ε (to_rank_index x) * level_theta_coordinates M τ z (rank_index_equiv σ x) := by
  rcases x with (c | c) | ⟨c, j⟩ <;> rfl

private def rank_monomial_value (ε : Der_100 g M → ℂ) (m : level_coordinate_space g M →₀ ℕ) :
    ℂ :=
  ∏ x, ε (to_rank_index x) ^ m x

private lemma monomial_phase_eq_prod (ε : Der_100 g M → ℂ)
    (m : level_coordinate_space g M →₀ ℕ) :
    rank_monomial_value ε m = ∏ s : monomial_index_type m, ε (to_rank_index s.1) := by
  rw [rank_monomial_value, Fintype.prod_sigma]
  simp

private def level_polynomial_transform (σ : Der_100 g M ≃ Der_100 g M)
    (ε : Der_100 g M → ℂ) (P : MvPolynomial (level_coordinate_space g M) ℂ) :
    MvPolynomial (level_coordinate_space g M) ℂ :=
  ∑ m ∈ P.support,
    monomial (Finsupp.equivMapDomain (rank_index_equiv σ) m) (P.coeff m * rank_monomial_value ε m)

private lemma eval_rank_transform (τ : Matrix (Fin g) (Fin g) ℂ) (z : Fin g → ℂ)
    (σ : Der_100 g M ≃ Der_100 g M) (ε : Der_100 g M → ℂ)
    (P : MvPolynomial (level_coordinate_space g M) ℂ) :
    eval (level_theta_coordinates M τ z) (level_polynomial_transform σ ε P) =
      eval (level_coordinate_function M τ σ ε z) P := by
  rw [eval_eq' (level_coordinate_function M τ σ ε z), level_polynomial_transform, map_sum]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [eval_monomial, Finsupp.prod_fintype _ _ (fun _ => pow_zero _), mul_assoc]
  congr 1
  simp only [transformed_coordinate_eq_mul, mul_pow, Finset.prod_mul_distrib, rank_monomial_value,
    Finsupp.equivMapDomain_apply]
  congr 1
  exact Fintype.prod_equiv (rank_index_equiv σ).symm _ _ fun y => by simp

private lemma fourier_coeff_eq_sum_of_support (P : MvPolynomial (level_coordinate_space g M) ℂ)
    (S : Finset (level_coordinate_space g M →₀ ℕ)) (hS : P.support ⊆ S)
    (A : Matrix (Fin g) (Fin g) ℚ) (v : Fin g → ℚ) :
    evaluate_level_polynomial P A v = ∑ m ∈ S, P.coeff m * theta_monomial_value m A v :=
  Finset.sum_subset hS fun m _ hm => by rw [notMem_support_iff.mp hm, zero_mul]

private lemma fourier_coeff_rank_transform (σ : Der_100 g M ≃ Der_100 g M)
    (ε : Der_100 g M → ℂ) (P : MvPolynomial (level_coordinate_space g M) ℂ)
    (A : Matrix (Fin g) (Fin g) ℚ) (v : Fin g → ℚ) :
    evaluate_level_polynomial (level_polynomial_transform σ ε P) A v =
      ∑ m ∈ P.support, P.coeff m * rank_monomial_value ε m *
        theta_monomial_value (Finsupp.equivMapDomain (rank_index_equiv σ) m) A v := by
  classical
  have hinj : Function.Injective
      (Finsupp.equivMapDomain (M := ℕ) (rank_index_equiv σ)) := fun m m' h => by
    exact Finsupp.ext fun x => by simpa using DFunLike.congr_fun h (rank_index_equiv σ x)
  have hcoeff : ∀ m ∈ P.support,
      (level_polynomial_transform σ ε P).coeff (Finsupp.equivMapDomain (rank_index_equiv σ) m) =
        P.coeff m * rank_monomial_value ε m := by
    intro m hm
    rw [level_polynomial_transform, coeff_sum]
    simp only [coeff_monomial, hinj.eq_iff]
    rw [Finset.sum_eq_single m (fun b _ hb => by simp [hb]) (fun h => absurd hm h)]
    simp
  have hsupp : (level_polynomial_transform σ ε P).support ⊆
      P.support.image (Finsupp.equivMapDomain (rank_index_equiv σ)) := by
    intro m' hm'
    rw [mem_support_iff] at hm'
    by_contra h
    apply hm'
    rw [level_polynomial_transform, coeff_sum]
    refine Finset.sum_eq_zero fun m hm => ?_
    simp only [coeff_monomial, ite_eq_right_iff]
    exact fun h' => absurd (Finset.mem_image.mpr ⟨m, hm, h'⟩) h
  rw [fourier_coeff_eq_sum_of_support _ _ hsupp, Finset.sum_image fun m _ m' _ h => hinj h]
  exact Finset.sum_congr rfl fun m hm => by rw [hcoeff m hm]

private lemma finite_gram_fiber (hM : 0 < M) (m : level_coordinate_space g M →₀ ℕ)
    (A : Matrix (Fin g) (Fin g) ℚ) :
    {n : monomial_index_type m → Fin g → ℤ | rational_gram_matrix n = A}.Finite := by
  refine (Set.Finite.pi fun _ => Set.Finite.pi fun j =>
    Set.finite_Icc (-(⌈A j j⌉ + 2)) (⌈A j j⌉ + 2)).subset fun n hn => ?_
  simp only [Set.mem_ofPred_eq] at hn
  simp only [Set.mem_pi, Set.mem_univ, true_implies, Set.mem_Icc]
  intro s j
  have hsq : rational_lattice_shift n s j * rational_lattice_shift n s j ≤ A j j := by
    rw [← hn, rational_gram_matrix, Matrix.sum_apply]
    exact Finset.single_le_sum (f := fun s => rational_lattice_shift n s j * rational_lattice_shift n s j)
      (fun _ _ => mul_self_nonneg _) (Finset.mem_univ s)
  have hshift : rational_lattice_shift n s j =
      (n s j : ℚ) + (((to_rank_index s.1).1 j : ℕ) : ℚ) / M := rfl
  have hM' : (0 : ℚ) < M := by exact_mod_cast hM
  have ha0 : (0 : ℚ) ≤ (((to_rank_index s.1).1 j : ℕ) : ℚ) / M := by positivity
  have harnack_imaginary_part : (((to_rank_index s.1).1 j : ℕ) : ℚ) / M ≤ 1 := by
    rw [div_le_one hM']
    exact_mod_cast ((to_rank_index s.1).1 j).isLt.le
  have hc := Int.le_ceil (A j j)
  have h1 : ((n s j : ℤ) : ℚ) ≤ ((⌈A j j⌉ + 2 : ℤ) : ℚ) := by
    push_cast
    nlinarith [sq_nonneg (rational_lattice_shift n s j - 1)]
  have h2 : ((-(⌈A j j⌉ + 2) : ℤ) : ℚ) ≤ ((n s j : ℤ) : ℚ) := by
    push_cast
    nlinarith [sq_nonneg (rational_lattice_shift n s j + 1)]
  exact ⟨by exact_mod_cast h2, by exact_mod_cast h1⟩

private def monomial_index_equivalence (σ : Der_100 g M ≃ Der_100 g M)
    (m : level_coordinate_space g M →₀ ℕ) :
    monomial_index_type (Finsupp.equivMapDomain (rank_index_equiv σ) m) ≃ monomial_index_type m :=
  Equiv.sigmaCongrLeft (β := fun x => Fin (m x)) (rank_index_equiv σ).symm

private lemma sum_monomial_index_reindex {X : Type*} [AddCommMonoid X]
    (σ : Der_100 g M ≃ Der_100 g M) (m : level_coordinate_space g M →₀ ℕ)
    (n : monomial_index_type m → Fin g → ℤ) (f : level_coordinate_space g M → (Fin g → ℤ) → X) :
    ∑ s : monomial_index_type (Finsupp.equivMapDomain (rank_index_equiv σ) m), f s.1 (n (monomial_index_equivalence σ m s)) =
      ∑ s : monomial_index_type m, f (rank_index_equiv σ s.1) (n s) :=
  Fintype.sum_equiv (monomial_index_equivalence σ m) _ _ fun s => by
    show f s.1 _ = f (rank_index_equiv σ ((rank_index_equiv σ).symm s.1)) _
    rw [Equiv.apply_symm_apply]

private lemma monomial_index_reindex (σ : Der_100 g M ≃ Der_100 g M)
    (m : level_coordinate_space g M →₀ ℕ) (s : monomial_index_type (Finsupp.equivMapDomain (rank_index_equiv σ) m)) :
    s.1 = rank_index_equiv σ (monomial_index_equivalence σ m s).1 :=
  ((rank_index_equiv σ).apply_symm_apply s.1).symm

private lemma rational_label_reindex (σ : Der_100 g M ≃ Der_100 g M)
    (hσ1 : ∀ c, (σ c).1 = c.1) (m : level_coordinate_space g M →₀ ℕ) (n : monomial_index_type m → Fin g → ℤ)
    (s : monomial_index_type (Finsupp.equivMapDomain (rank_index_equiv σ) m)) :
    rational_lattice_shift (fun s => n (monomial_index_equivalence σ m s)) s = rational_lattice_shift n (monomial_index_equivalence σ m s) := by
  funext j
  simp only [rational_lattice_shift]
  rw [monomial_index_reindex σ m s, to_rank_index_apply, hσ1]

private lemma exp_eq_level_coefficient_pow (k : ℕ) (x : ℤ) :
    Complex.exp (2 * Real.pi * Complex.I * (((k * x / (M ^ 2 : ℕ) : ℚ)) : ℂ)) =
      complex_level_coefficient M k ^ x := by
  rw [complex_level_coefficient, ← Complex.exp_int_mul]
  congr 1
  push_cast
  ring

private lemma exp_shift_phase_identity (φ : ℂ ≃+* ℂ) (k : ℕ)
    (hφ : φ (complex_level_coefficient M 1) = complex_level_coefficient M k) (hM : 0 < M) (n : ℤ) (a b : ℕ) :
    Complex.exp (2 * Real.pi * Complex.I * ((a : ℂ) * ((k * b / M : ℕ) : ℂ) / M)) *
        Complex.exp (2 * Real.pi * Complex.I *
          ((((n : ℚ) + (a : ℚ) / M) * ((k * b % M : ℕ) : ℚ) / M : ℚ) : ℂ)) =
      φ (Complex.exp (2 * Real.pi * Complex.I *
        ((((n : ℚ) + (a : ℚ) / M) * (b : ℚ) / M : ℚ) : ℂ))) := by
  have first_period_eq : (M : ℚ) ≠ 0 := by exact_mod_cast hM.ne'
  have hx : (((n : ℚ) + (a : ℚ) / M) * (b : ℚ) / M : ℚ) =
      (((1 : ℕ) : ℚ) * ((n * M + a) * b : ℤ) / (M ^ 2 : ℕ) : ℚ) := by
    push_cast
    field_simp
  rw [hx, exp_eq_level_coefficient_pow, map_zpow₀, hφ, ← exp_eq_level_coefficient_pow,
    ← Complex.exp_add, Complex.exp_eq_exp_iff_exists_int]
  have hdm := Nat.mod_add_div (k * b) M
  generalize k * b % M = r at hdm ⊢
  generalize k * b / M = q at hdm ⊢
  have hr : (r : ℂ) = k * b - M * q := by
    rw [eq_sub_iff_add_eq]
    exact_mod_cast hdm
  refine ⟨-(n * q), ?_⟩
  push_cast
  rw [hr]
  have h_loc_10337 : (M : ℂ) ≠ 0 := by exact_mod_cast hM.ne'
  field_simp
  ring

private lemma monomial_phase_shift (hM : 0 < M) (φ : ℂ ≃+* ℂ) (k : ℕ)
    (hφ : φ (complex_level_coefficient M 1) = complex_level_coefficient M k)
    (σ : Der_100 g M ≃ Der_100 g M) (hσ : ∀ c, σ c = shift_derivation_index hM k c)
    (m : level_coordinate_space g M →₀ ℕ) (n : monomial_index_type m → Fin g → ℤ) :
    rank_monomial_value (rank_condition_coefficient M k) m * theta_monomial_term (fun s => n (monomial_index_equivalence σ m s)) =
      φ (theta_monomial_term n) := by
  have h_le_562 := sum_monomial_index_reindex σ m n fun x t => ∑ j,
    ((t j : ℚ) + (((to_rank_index x).1 j : ℕ) : ℚ) / M) *
      (((to_rank_index x).2 j : ℕ) : ℚ) / M
  simp only [theta_monomial_term, rational_lattice_shift]
  rw [h_le_562, monomial_phase_eq_prod]
  simp only [to_rank_index_apply, hσ, shift_derivation_index, rank_condition_coefficient, Rat.cast_sum,
    Finset.mul_sum, Complex.exp_sum, ← Finset.prod_mul_distrib, map_prod]
  refine Finset.prod_congr rfl fun s _ => Finset.prod_congr rfl fun j _ => ?_
  exact exp_shift_phase_identity φ k hφ hM (n s j) _ _

private lemma fourier_coeff_shift (hM : 0 < M) (φ : ℂ ≃+* ℂ) (k : ℕ)
    (hφ : φ (complex_level_coefficient M 1) = complex_level_coefficient M k)
    (σ : Der_100 g M ≃ Der_100 g M) (hσ : ∀ c, σ c = shift_derivation_index hM k c)
    (m : level_coordinate_space g M →₀ ℕ) (A : Matrix (Fin g) (Fin g) ℚ) (v : Fin g → ℚ) :
    rank_monomial_value (rank_condition_coefficient M k) m *
        theta_monomial_value (Finsupp.equivMapDomain (rank_index_equiv σ) m) A v =
      φ (theta_monomial_value m A v) := by
  have hσ1 : ∀ x : level_coordinate_space g M,
      (to_rank_index (rank_index_equiv σ x)).1 = (to_rank_index x).1 := by
    intro x
    rw [to_rank_index_apply, hσ]
    rfl
  have h_loc_6586 : ∀ c, (σ c).1 = c.1 := fun c => by rw [hσ]; rfl
  have h_loc_6126 : ∀ n : monomial_index_type m → Fin g → ℤ,
      rational_gram_matrix (fun s => n (monomial_index_equivalence σ m s)) = rational_gram_matrix n := by
    intro n
    simp only [rational_gram_matrix, rational_label_reindex σ h_loc_6586 m n]
    exact Equiv.sum_comp (monomial_index_equivalence σ m)
      (fun s => Matrix.of fun j l => rational_lattice_shift n s j * rational_lattice_shift n s l)
  have hz : ∀ n : monomial_index_type m → Fin g → ℤ,
      monomial_frequency (fun s => n (monomial_index_equivalence σ m s)) = monomial_frequency n := by
    intro n
    have h_loc_21163 : ∀ s : monomial_index_type (Finsupp.equivMapDomain (rank_index_equiv σ) m),
        level_coordinate_flag s.1 = level_coordinate_flag (monomial_index_equivalence σ m s).1 := fun s => by
      rw [monomial_index_reindex σ m s, rank_reindex_preserves_degree]
    simp only [monomial_frequency, rational_label_reindex σ h_loc_6586 m n, h_loc_21163]
    exact Equiv.sum_comp (monomial_index_equivalence σ m)
      (fun s => if level_coordinate_flag s.1 then rational_lattice_shift n s else 0)
  have hw : ∀ n : monomial_index_type m → Fin g → ℤ,
      monomial_lattice_weight (fun s => n (monomial_index_equivalence σ m s)) = monomial_lattice_weight n := by
    intro n
    unfold monomial_lattice_weight
    refine Fintype.prod_equiv (monomial_index_equivalence σ m) _ _ fun s => ?_
    rw [rational_label_reindex σ h_loc_6586 m n s]
    conv_lhs => rw [monomial_index_reindex σ m s]
    exact rank_reindex_preserves_weight σ (rational_lattice_shift n (monomial_index_equivalence σ m s)) _
  let E : {n : monomial_index_type m → Fin g → ℤ // rational_gram_matrix n = A ∧ monomial_frequency n = v} ≃
      {n : monomial_index_type (Finsupp.equivMapDomain (rank_index_equiv σ) m) → Fin g → ℤ //
        rational_gram_matrix n = A ∧ monomial_frequency n = v} :=
    Equiv.subtypeEquiv (Equiv.arrowCongr (monomial_index_equivalence σ m).symm (Equiv.refl _)) fun n => by
      show _ ↔ rational_gram_matrix (fun s => n (monomial_index_equivalence σ m s)) = A ∧
        monomial_frequency (fun s => n (monomial_index_equivalence σ m s)) = v
      rw [h_loc_6126, hz]
  have : Finite {n : monomial_index_type m → Fin g → ℤ //
      rational_gram_matrix n = A ∧ monomial_frequency n = v} :=
    ((finite_gram_fiber hM m A).subset fun n hn => hn.1).to_subtype
  let := Fintype.ofFinite {n : monomial_index_type m → Fin g → ℤ //
      rational_gram_matrix n = A ∧ monomial_frequency n = v}
  unfold theta_monomial_value
  rw [← Equiv.tsum_eq E (fun n => (monomial_lattice_weight n.1 : ℂ) * theta_monomial_term n.1), tsum_fintype,
    tsum_fintype, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun n _ => ?_
  have hE : (E n).1 = fun s => n.1 (monomial_index_equivalence σ m s) := rfl
  rw [map_mul, map_ratCast, hE, hw, ← monomial_phase_shift hM φ k hφ σ hσ m n.1]
  ring

private theorem rank_shift_criterion (hM : 0 < M)
    (h : level_theta_polynomial_expansion g M) : bounded_polynomial_condition g M hM := by
  intro φ k _ hφ σ hσ Q τ' z hτ
  have hs := (h hM (level_polynomial_transform σ (rank_condition_coefficient M k) (Q.map (φ : ℂ →+* ℂ))) τ' z hτ).2
  rw [eval_rank_transform] at hs
  have hc : ∀ TorsionActionCompatibility : Matrix (Fin g) (Fin g) ℚ × (Fin g → ℚ),
      evaluate_level_polynomial (level_polynomial_transform σ (rank_condition_coefficient M k) (Q.map (φ : ℂ →+* ℂ))) TorsionActionCompatibility.1 TorsionActionCompatibility.2 =
        φ (evaluate_level_polynomial Q TorsionActionCompatibility.1 TorsionActionCompatibility.2) := by
    intro TorsionActionCompatibility
    rw [fourier_coeff_rank_transform,
      support_map_of_injective _ (φ : ℂ →+* ℂ).injective, evaluate_level_polynomial, map_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [coeff_map, map_mul, mul_assoc, fourier_coeff_shift hM φ k hφ σ hσ]
    rfl
  simp only [hc] at hs
  exact hs

theorem polynomial_condition_of_pos (g M : ℕ) (hM : 0 < M) :
    bounded_polynomial_condition g M hM :=
  rank_shift_criterion hM level_polynomial_condition_holds_1

end w_arith.AbelianHeights_1
