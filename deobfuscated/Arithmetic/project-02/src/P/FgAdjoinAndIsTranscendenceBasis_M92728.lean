import P.ModelLiftingPrinciples_M15797
import P.TorusApproximationOfLinearMaps_M81413

noncomputable section

open MvPolynomial
open scoped LaurentSeries

namespace w_arith.PolynomialLinearAlgebra_1.Genus_1.real_matrix_finite_family_condition.PolynomialScalarExtension
open HahnSeries (single)

variable {R : Type} [CommRing R]

theorem polynomial_bound_of_matrix_local_bound {R₁ : Type} [CommRing R₁] {a b : ℕ} {y z : R₁⸨X⸩}
    {F : MvPolynomial (Fin 2) R₁} (h : matrix_local_bound a b y z F) : laurent_polynomial_relation a b y z F :=
  ⟨h.2, fun i j => by rw [h.1]; rfl⟩


theorem laurent_series_condition_map {R' : Type} [CommRing R'] (ρ : R →+* R') {k : ℕ} {y : R⸨X⸩} (hy : laurent_series_condition k y) :
    laurent_series_condition k (y.map ρ) :=
  ⟨by simp [hy.1], fun n hn => by simp [hy.2 n hn]⟩

theorem aeval_map_laurent_series {R' : Type} [CommRing R'] (ρ : R →+* R') (y z : R⸨X⸩)
    (F : MvPolynomial (Fin 2) R) :
    aeval ![y.map ρ, z.map ρ] (MvPolynomial.map ρ F) = (aeval ![y, z] F).map ρ := by
  have h1 : (BaseChange.laurent_scalar_extension ρ).comp (algebraMap R R⸨X⸩) = (algebraMap R' R'⸨X⸩).comp ρ := by
    refine RingHom.ext fun c => ?_
    simp [BaseChange.map_series_eq, algebra_map_eq_single_zero_3, BaseChange.map_single_1]
  have h2 : (fun i => BaseChange.laurent_scalar_extension ρ (![y, z] i)) = ![y.map ρ, z.map ρ] := by
    funext i; fin_cases i <;> rfl
  rw [show (aeval ![y, z] F).map ρ = BaseChange.laurent_scalar_extension ρ (aeval ![y, z] F) from rfl, aeval_def, aeval_def,
    MvPolynomial.hom_eval₂, h1, h2, MvPolynomial.eval₂_map]

theorem matrix_local_bound_map {R' : Type} [CommRing R'] (ρ : R →+* R') {a b : ℕ} {y z : R⸨X⸩}
    {F : MvPolynomial (Fin 2) R} (h : matrix_local_bound a b y z F) :
    matrix_local_bound a b (y.map ρ) (z.map ρ) (MvPolynomial.map ρ F) := by
  refine ⟨?_, fun m hm => h.2 m ?_⟩
  · rw [aeval_map_laurent_series, h.1, ← BaseChange.map_series_eq, map_zero]
  · have e : MvPolynomial.map ρ F - X 1 ^ a + X 0 ^ b = MvPolynomial.map ρ (F - X 1 ^ a + X 0 ^ b) := by
      simp
    rw [e] at hm
    exact MvPolynomial.support_map_subset _ _ hm

def all_support_weights_le (a b N : ℕ) (P : MvPolynomial (Fin 2) R) : Prop :=
  ∀ m ∈ P.support, m 0 * a + m 1 * b ≤ N

theorem all_support_weights_le.mono {a b N N' : ℕ} {P : MvPolynomial (Fin 2) R} (h : all_support_weights_le a b N P) (hN : N ≤ N') :
    all_support_weights_le a b N' P :=
  fun m hm => (h m hm).trans hN

theorem weighted_degree_constant (a b : ℕ) (c : R) : all_support_weights_le a b 0 (C c : MvPolynomial (Fin 2) R) := by
  classical
  intro m hm
  rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_C] at hm
  split_ifs at hm with h
  · subst h; simp
  · exact absurd rfl hm

theorem binary_variable_weighted_degree (a b : ℕ) (i : Fin 2) :
    all_support_weights_le a b (if i = 0 then a else b) (X i : MvPolynomial (Fin 2) R) := by
  classical
  intro m hm
  rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_X] at hm
  split_ifs at hm with h
  · subst h; fin_cases i <;> simp
  · exact absurd rfl hm

theorem all_support_weights_le.add {a b N : ℕ} {P Q : MvPolynomial (Fin 2) R} (hP : all_support_weights_le a b N P)
    (hQ : all_support_weights_le a b N Q) : all_support_weights_le a b N (P + Q) := by
  classical
  intro m hm
  rcases Finset.mem_union.1 (MvPolynomial.support_add hm) with h | h
  exacts [hP m h, hQ m h]

theorem all_support_weights_le.exi_106 {a b N : ℕ} {P : MvPolynomial (Fin 2) R} (hP : all_support_weights_le a b N P) :
    all_support_weights_le a b N (-P) :=
  fun m hm => hP m (by rwa [MvPolynomial.support_neg] at hm)

theorem all_support_weights_le.fg_adjoin_and_is_transcendence_basis {a b N : ℕ} {P Q : MvPolynomial (Fin 2) R} (hP : all_support_weights_le a b N P)
    (hQ : all_support_weights_le a b N Q) : all_support_weights_le a b N (P - Q) := by
  rw [sub_eq_add_neg]; exact hP.add hQ.exi_106

theorem all_support_weights_le.mul {a b N M : ℕ} {P Q : MvPolynomial (Fin 2) R} (hP : all_support_weights_le a b N P)
    (hQ : all_support_weights_le a b M Q) : all_support_weights_le a b (N + M) (P * Q) := by
  classical
  intro m hm
  obtain ⟨m₁, h₁, m₂, h₂, rfl⟩ := Finset.mem_add.1 (MvPolynomial.support_mul P Q hm)
  have e₁ := hP m₁ h₁
  have e₂ := hQ m₂ h₂
  simp only [Finsupp.add_apply, add_mul]
  linarith

theorem all_support_weights_le.pow {a b N : ℕ} {P : MvPolynomial (Fin 2) R} (hP : all_support_weights_le a b N P) (n : ℕ) :
    all_support_weights_le a b (n * N) (P ^ n) := by
  induction n with
  | zero => simpa using weighted_degree_constant a b (1 : R)
  | succ n ih => rw [pow_succ]; exact (ih.mul hP).mono (by rw [add_mul, one_mul])

theorem all_support_weights_le.pol_100 {a b N : ℕ} {ι : Type} (s : Finset ι) (P : ι → MvPolynomial (Fin 2) R)
    (h : ∀ i ∈ s, all_support_weights_le a b N (P i)) : all_support_weights_le a b N (∑ i ∈ s, P i) := by
  classical
  induction s using Finset.induction_on with
  | empty => intro m hm; simp at hm
  | insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self _ _)).add (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

theorem all_support_weights_le.is_homogeneous_bind_bihomogeneous {a b N : ℕ} {P : MvPolynomial (Fin 2) R} (hP : all_support_weights_le a b N P) :
    all_support_weights_le a b N (bind₁ ![(X 0 : MvPolynomial (Fin 2) R), X 1 - 1] P) := by
  classical
  rw [P.as_sum, map_sum]
  refine all_support_weights_le.pol_100 _ _ fun m hm => ?_
  have e : bind₁ ![(X 0 : MvPolynomial (Fin 2) R), X 1 - 1] (monomial m (P.coeff m)) =
      C (P.coeff m) * ((X 0) ^ m 0 * (X 1 - 1) ^ m 1) := by
    rw [show bind₁ ![(X 0 : MvPolynomial (Fin 2) R), X 1 - 1] (monomial m (P.coeff m)) =
      aeval ![(X 0 : MvPolynomial (Fin 2) R), X 1 - 1] (monomial m (P.coeff m)) from rfl,
      aeval_monomial, Finsupp.prod_fintype _ _ (by simp), Fin.prod_univ_two]
    simp [MvPolynomial.algebraMap_eq]
  rw [e]
  have h1 : all_support_weights_le a b b (X 1 - 1 : MvPolynomial (Fin 2) R) :=
    (by simpa using binary_variable_weighted_degree (R := R) a b 1 : all_support_weights_le a b b _).fg_adjoin_and_is_transcendence_basis
      ((by simpa using weighted_degree_constant (R := R) a b 1 : all_support_weights_le a b 0 _).mono (Nat.zero_le _))
  have h0 : all_support_weights_le a b a (X 0 : MvPolynomial (Fin 2) R) := by simpa using binary_variable_weighted_degree (R := R) a b 0
  refine ((weighted_degree_constant a b _).mul ((h0.pow (m 0)).mul (h1.pow (m 1)))).mono ?_
  have := hP m hm
  rw [zero_add]
  exact this

theorem weighted_degree_shifted_pow_sub_pow (a b n : ℕ) :
    all_support_weights_le a b (n * b) ((X 1 - 1 : MvPolynomial (Fin 2) R) ^ (n + 1) - X 1 ^ (n + 1)) := by
  have h1 : all_support_weights_le a b b (X 1 : MvPolynomial (Fin 2) R) := by simpa using binary_variable_weighted_degree (R := R) a b 1
  have hc : all_support_weights_le a b b (X 1 - 1 : MvPolynomial (Fin 2) R) :=
    h1.fg_adjoin_and_is_transcendence_basis ((by simpa using weighted_degree_constant (R := R) a b 1 : all_support_weights_le a b 0 _).mono (Nat.zero_le _))
  induction n with
  | zero =>
    have e : (X 1 - 1 : MvPolynomial (Fin 2) R) ^ (0 + 1) - X 1 ^ (0 + 1) = C (-1) := by simp
    rw [e]; exact (weighted_degree_constant a b _).mono (Nat.zero_le _)
  | succ n ih =>
    have e : (X 1 - 1 : MvPolynomial (Fin 2) R) ^ (n + 1 + 1) - X 1 ^ (n + 1 + 1) =
        (X 1 - 1) * ((X 1 - 1) ^ (n + 1) - X 1 ^ (n + 1)) - X 1 ^ (n + 1) := by ring
    rw [e]
    refine (hc.mul ih).mono (le_of_eq (by ring)) |>.fg_adjoin_and_is_transcendence_basis ?_
    exact (h1.pow (n + 1)).mono (le_of_eq (by ring))

theorem weighted_support_bound_translate {a b : ℕ} (ha : 0 < a) (hb : 0 < b) {F : MvPolynomial (Fin 2) R}
    (hF : ∀ m ∈ (F - X 1 ^ a + X 0 ^ b).support, m 0 * a + m 1 * b < a * b) :
    ∀ m ∈ (bind₁ ![(X 0 : MvPolynomial (Fin 2) R), X 1 - 1] F - X 1 ^ a + X 0 ^ b).support, m 0 * a + m 1 * b < a * b := by
  obtain ⟨n, rfl⟩ : ∃ n, a = n + 1 := ⟨a - 1, by omega⟩
  have e : bind₁ ![(X 0 : MvPolynomial (Fin 2) R), X 1 - 1] F - X 1 ^ (n + 1) + X 0 ^ b =
      bind₁ ![(X 0 : MvPolynomial (Fin 2) R), X 1 - 1] (F - X 1 ^ (n + 1) + X 0 ^ b) + ((X 1 - 1) ^ (n + 1) - X 1 ^ (n + 1)) := by
    simp only [map_add, map_sub, map_pow, bind₁_X_right]
    simp
    ring
  have hw : all_support_weights_le (n + 1) b ((n + 1) * b - 1) (F - X 1 ^ (n + 1) + X 0 ^ b) :=
    fun m hm => by have := hF m hm; omega
  have hw' := (hw.is_homogeneous_bind_bihomogeneous).add ((weighted_degree_shifted_pow_sub_pow (R := R) (n + 1) b n).mono
    (show n * b ≤ (n + 1) * b - 1 by rw [add_mul, one_mul]; omega))
  intro m hm
  rw [e] at hm
  have := hw' m hm
  have : 0 < (n + 1) * b := Nat.mul_pos ha hb
  omega

theorem laurent_series_condition_add_one {k : ℕ} {y : R⸨X⸩} (hk : 0 < k) (hy : laurent_series_condition k y) : laurent_series_condition k (y + 1) := by
  refine ⟨?_, fun n hn => ?_⟩
  · simp [HahnSeries.coeff_one, hy.1, show (-(k : ℤ)) ≠ 0 by omega]
  · simp [HahnSeries.coeff_one, hy.2 n hn, show n ≠ 0 by omega]

theorem coprime_succ (n : ℕ) : n.Coprime (n + 1) :=
  Nat.coprime_self_add_right.2 (Nat.coprime_one_right n)


end w_arith.PolynomialLinearAlgebra_1.Genus_1.real_matrix_finite_family_condition.PolynomialScalarExtension
