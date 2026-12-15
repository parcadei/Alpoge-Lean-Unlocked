module
public import P.AevalNeZeroOfIndependentVars_M43705
import P.HeightMulLe_M99787

@[expose] public section

noncomputable section
namespace Corollaries_1.Curves_1.NumberFieldSubextension_1
open NumberField Module Polynomial IntermediateField w_arith.V w_arith.V.EffectiveForm_1 AbcStatement_1 Corollaries_1.DifferentialMatrixModel

section DifferentialCoordinateSystem
variable {F K : Type} [Field F] [NumberField F] [Field K] [Algebra F K]

structure PolynomialMultiplicationTable (F K : Type) [Field F] [NumberField F] [Field K] [Algebra F K]
    (M n c : ℕ) (A : ℝ) where
  x : K
  b : Fin M → K
  T : Fin M → Fin M → Fin M → F[X]
  δ : Derivation F K K
  ε : F
  Q : F[X]
  e : Option (Fin M) → Fin M → F[X]
  indep : ∀ p : Fin M → F[X], ∑ a, aeval x (p a) * b a = 0 → ∀ a, p a = 0
  mul_eq : ∀ l l', b l * b l' = ∑ a, aeval x (T l l' a) * b a
  delta_eq_neg_twice : δ x = algebraMap F K ε
  ε_eq : ε = 1 ∨ ε = -1
  q_ne_zero_1 : Q ≠ 0
  eval_fderiv_eq_sum : ∀ i, aeval x Q * i.elim 1 (fun l => δ (b l)) = ∑ a, aeval x (e i a) * b a
  transition_bound : ∀ l l' a, has_degree_height_bounds n (c * A) (T l l' a)
  scaled_extension_bound : has_degree_height_bounds n (c * A) Q
  basis_bound : ∀ i a, has_degree_height_bounds n (c * A) (e i a)

def PolynomialMultiplicationTable.v {M n c : ℕ} {A : ℝ} (𝓒 : PolynomialMultiplicationTable F K M n c A) (i : Option (Fin M)) : K :=
  i.elim 1 fun l => 𝓒.δ (𝓒.b l)

def dedekind_ideal_condition_holds_4 (M n c : ℕ) : ℕ := (M + n + c + 2) ^ 20


theorem has_degree_height_bounds.polynomial_bounds_mono {p : F[X]} {d d' β K K' k k' : ℕ} {A : ℝ} (hA : 1 ≤ A)
    (hp : has_degree_height_bounds d (((K * β ^ k : ℕ) : ℝ) * A) p) (hd : d ≤ d') (hK : K ≤ K') (hk : k ≤ k')
    (hβ : 1 ≤ β) : has_degree_height_bounds d' (((K' * β ^ k' : ℕ) : ℝ) * A) p := by
  refine hp.mono hd (mul_le_mul_of_nonneg_right ?_ (by linarith))
  exact_mod_cast Nat.mul_le_mul hK (Nat.pow_le_pow_right hβ hk)

theorem has_degree_height_bounds.degree_height_bounds_mul_1 {p p' : F[X]} {n β j j' K K' k : ℕ} {A : ℝ} (hA : 1 ≤ A)
    (hn : n ≤ β) (hβ : 1 ≤ β) (hp : has_degree_height_bounds (j * n) (((K * β ^ k : ℕ) : ℝ) * A) p)
    (hp' : has_degree_height_bounds (j' * n) (((K' * β ^ k : ℕ) : ℝ) * A) p') :
    has_degree_height_bounds ((j + j') * n) ((((j + j' + 1) * (K + K' + 1) * β ^ (k + 1) : ℕ) : ℝ) * A)
      (p * p') := by
  refine (degree_height_bounds_mul hA hp hp').mono (by rw [add_mul])
    (mul_le_mul_of_nonneg_right ?_ (by linarith))
  have h_le_8150 : 1 ≤ β ^ k := Nat.one_le_pow _ _ hβ
  have h1 : j * n + j' * n + 1 ≤ (j + j' + 1) * β := by nlinarith
  have h2 : K * β ^ k + K' * β ^ k + 1 ≤ (K + K' + 1) * β ^ k := by nlinarith
  have h3 := Nat.mul_le_mul h1 h2
  exact_mod_cast h3.trans (le_of_eq (by ring))

theorem has_degree_height_bounds.degree_height_bounds_step {ι : Type} (s : Finset ι) (p : ι → F[X]) {d β K k : ℕ} {A : ℝ}
    (hA : 1 ≤ A) (hs : s.card ≤ β) (hβ : 1 ≤ β)
    (hp : ∀ i ∈ s, has_degree_height_bounds d (((K * β ^ k : ℕ) : ℝ) * A) (p i)) :
    has_degree_height_bounds d ((((K + 1) * β ^ (k + 1) : ℕ) : ℝ) * A) (∑ i ∈ s, p i) := by
  refine (degree_height_bounds_sum s p hA hp).mono le_rfl (mul_le_mul_of_nonneg_right ?_ (by linarith))
  have h_le_8150 : 1 ≤ β ^ k := Nat.one_le_pow _ _ hβ
  have h2 : K * β ^ k + 1 ≤ (K + 1) * β ^ k := by nlinarith
  have h3 := Nat.mul_le_mul hs h2
  exact_mod_cast h3.trans (le_of_eq (by ring))

theorem has_degree_height_bounds.derivative_degree_height_bounds {p : F[X]} {n β K k : ℕ} {A : ℝ} (hA : 1 ≤ A) (hn : n ≤ β)
    (hβ : 1 ≤ β) (hp : has_degree_height_bounds (1 * n) (((K * β ^ k : ℕ) : ℝ) * A) p) :
    has_degree_height_bounds (1 * n) ((((K + 1) * β ^ (k + 1) : ℕ) : ℝ) * A) (derivative p) := by
  refine (degree_height_bounds_derivative hA hp).mono le_rfl (mul_le_mul_of_nonneg_right ?_ (by linarith))
  have h_le_8150 : 1 ≤ β ^ k := Nat.one_le_pow _ _ hβ
  have h2 : K * β ^ k + 1 ≤ (K + 1) * β ^ k := by nlinarith
  have h1 : 1 * n ≤ β := by omega
  have h3 := Nat.mul_le_mul h1 h2
  exact_mod_cast h3.trans (le_of_eq (by ring))

theorem has_degree_height_bounds.degree_height_bounds_sub_1 {p p' : F[X]} {d β K k : ℕ} {A : ℝ} (hA : 1 ≤ A) (hβ : 1 ≤ β)
    (hp : has_degree_height_bounds d (((K * β ^ k : ℕ) : ℝ) * A) p)
    (hp' : has_degree_height_bounds d (((K * β ^ k : ℕ) : ℝ) * A) p') :
    has_degree_height_bounds d ((((2 * K + 2) * β ^ k : ℕ) : ℝ) * A) (p - p') := by
  refine (degree_height_bounds_sub hA hp hp').mono le_rfl (mul_le_mul_of_nonneg_right ?_ (by linarith))
  have h_le_8150 : 1 ≤ β ^ k := Nat.one_le_pow _ _ hβ
  have : 2 * (K * β ^ k + 1) ≤ (2 * K + 2) * β ^ k := by nlinarith
  exact_mod_cast this

theorem has_degree_height_bounds.degree_height_bounds_of_power_le {p : F[X]} {d d' β K k e : ℕ} {A : ℝ} (hA : 1 ≤ A)
    (hp : has_degree_height_bounds d (((K * β ^ k : ℕ) : ℝ) * A) p) (hd : d ≤ d') (pullback_vector_eq : k ≤ e)
    (hK : K ≤ 3 ^ (e - k)) (hβ : 3 ≤ β) : has_degree_height_bounds d' (((β ^ e : ℕ) : ℝ) * A) p := by
  refine hp.mono hd (mul_le_mul_of_nonneg_right ?_ (by linarith))
  have h1 : K ≤ β ^ (e - k) := hK.trans (Nat.pow_le_pow_left hβ _)
  have h2 : K * β ^ k ≤ β ^ (e - k) * β ^ k := Nat.mul_le_mul_right _ h1
  rw [← pow_add, Nat.sub_add_cancel pullback_vector_eq] at h2
  exact_mod_cast h2

theorem has_degree_height_bounds.degree_height_bounds_sign_mul {p : F[X]} {d : ℕ} {h : ℝ} {ε : F} (hε : ε = 1 ∨ ε = -1)
    (hp : has_degree_height_bounds d h p) : has_degree_height_bounds d h (C ε * p) := by
  rcases hε with rfl | rfl
  · simpa using hp
  · simpa using degree_height_bounds_neg hp

theorem bounded_linear_representation.mono {x : K} {M : ℕ} {b : Fin M → K} {n n' : ℕ} {h h' : ℝ} {ι : Type}
    [Fintype ι] {v : ι → K} {f : K} (hs : bounded_linear_representation F x b n h v f) (hn : n ≤ n') (hh : h ≤ h') :
    bounded_linear_representation F x b n' h' v f := by
  obtain ⟨c, hc, rfl⟩ := hs
  exact ⟨c, fun l i => ⟨(hc l i).1.trans hn, fun j => ((hc l i).2 j).trans hh⟩, rfl⟩

def PolynomialMultiplicationTable.decode_assignment {M n c : ℕ} {A : ℝ} (𝓒 : PolynomialMultiplicationTable F K M n c A) (i : Option (Fin M))
    (l a : Fin M) : F[X] := ∑ a', 𝓒.e i a' * 𝓒.T l a' a

theorem PolynomialMultiplicationTable.multiplication_table_eval {M n c : ℕ} {A : ℝ} (𝓒 : PolynomialMultiplicationTable F K M n c A)
    (i : Option (Fin M)) (l : Fin M) :
    aeval 𝓒.x 𝓒.Q * (𝓒.b l * 𝓒.v i) = ∑ a, aeval 𝓒.x (𝓒.decode_assignment i l a) * 𝓒.b a := by
  have he : aeval 𝓒.x 𝓒.Q * 𝓒.v i = ∑ a, aeval 𝓒.x (𝓒.e i a) * 𝓒.b a := 𝓒.eval_fderiv_eq_sum i
  calc aeval 𝓒.x 𝓒.Q * (𝓒.b l * 𝓒.v i) = 𝓒.b l * (aeval 𝓒.x 𝓒.Q * 𝓒.v i) := by ring
    _ = ∑ a', aeval 𝓒.x (𝓒.e i a') * (𝓒.b l * 𝓒.b a') := by
        rw [he, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
    _ = ∑ a', ∑ a, aeval 𝓒.x (𝓒.e i a') * aeval 𝓒.x (𝓒.T l a' a) * 𝓒.b a := by
        refine Finset.sum_congr rfl fun a' _ => ?_
        rw [𝓒.mul_eq, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
    _ = ∑ a, aeval 𝓒.x (𝓒.decode_assignment i l a) * 𝓒.b a := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun a _ => ?_
        simp only [PolynomialMultiplicationTable.decode_assignment, map_sum, map_mul, Finset.sum_mul]

def PolynomialMultiplicationTable.con_101 {M n c : ℕ} {A : ℝ} (𝓒 : PolynomialMultiplicationTable F K M n c A) (P : Fin M → F[X])
    (i : Option (Fin M)) (a : Fin M) : F[X] := ∑ a₁, P a₁ * 𝓒.decode_assignment i a₁ a

theorem PolynomialMultiplicationTable.local_derivative_bound_of_unit {M n c : ℕ} {A : ℝ} (𝓒 : PolynomialMultiplicationTable F K M n c A)
    (P : Fin M → F[X]) (i : Option (Fin M)) :
    aeval 𝓒.x 𝓒.Q * ((∑ a, aeval 𝓒.x (P a) * 𝓒.b a) * 𝓒.v i) =
      ∑ a, aeval 𝓒.x (𝓒.con_101 P i a) * 𝓒.b a := by
  calc _ = ∑ a₁, aeval 𝓒.x (P a₁) * (aeval 𝓒.x 𝓒.Q * (𝓒.b a₁ * 𝓒.v i)) := by
        rw [Finset.sum_mul, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
    _ = ∑ a₁, ∑ a, aeval 𝓒.x (P a₁) * aeval 𝓒.x (𝓒.decode_assignment i a₁ a) * 𝓒.b a := by
        refine Finset.sum_congr rfl fun a₁ _ => ?_
        rw [𝓒.multiplication_table_eval, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
    _ = _ := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun a _ => ?_
        simp only [PolynomialMultiplicationTable.con_101, map_sum, map_mul, Finset.sum_mul]

def PolynomialMultiplicationTable.indexed_polynomial_row {M n c : ℕ} {A : ℝ} (𝓒 : PolynomialMultiplicationTable F K M n c A)
    (i : Option (Fin M) × Option (Fin M) × Option (Fin M)) (l : Fin M) : Fin M → F[X] :=
  𝓒.con_101 (𝓒.con_101 (𝓒.decode_assignment i.1 l) i.2.1) i.2.2

theorem PolynomialMultiplicationTable.eval_polynomial_row {M n c : ℕ} {A : ℝ} (𝓒 : PolynomialMultiplicationTable F K M n c A)
    (i : Option (Fin M) × Option (Fin M) × Option (Fin M)) (l : Fin M) :
    aeval 𝓒.x (𝓒.Q * 𝓒.Q * 𝓒.Q) * (𝓒.b l * triple_coordinate 𝓒.v i) =
      ∑ a, aeval 𝓒.x (𝓒.indexed_polynomial_row i l a) * 𝓒.b a := by
  rw [PolynomialMultiplicationTable.indexed_polynomial_row, ← 𝓒.local_derivative_bound_of_unit, ← 𝓒.local_derivative_bound_of_unit, ← 𝓒.multiplication_table_eval]
  simp only [triple_coordinate, map_mul]; ring

def PolynomialMultiplicationTable.multiplication_table_coordinate {M n c : ℕ} {A : ℝ} (𝓒 : PolynomialMultiplicationTable F K M n c A)
    (P : Fin M → F[X]) (a : Fin M) : F[X] :=
  C 𝓒.ε * (𝓒.Q * derivative (P a) - derivative 𝓒.Q * P a) + ∑ l, P l * 𝓒.e (some l) a

theorem PolynomialMultiplicationTable.denominator_sq_mul_delta_eq_sum {M n c : ℕ} {A : ℝ} (𝓒 : PolynomialMultiplicationTable F K M n c A)
    (σ : K) (P : Fin M → F[X]) (hσ : aeval 𝓒.x 𝓒.Q * σ = ∑ a, aeval 𝓒.x (P a) * 𝓒.b a) :
    aeval 𝓒.x (𝓒.Q * 𝓒.Q) * 𝓒.δ σ = ∑ a, aeval 𝓒.x (𝓒.multiplication_table_coordinate P a) * 𝓒.b a := by
  have hd : ∀ p : F[X], 𝓒.δ (aeval 𝓒.x p) = aeval 𝓒.x (derivative p) * algebraMap F K 𝓒.ε := by
    intro p; rw [Derivation.map_aeval, 𝓒.delta_eq_neg_twice, smul_eq_mul]
  have he : ∀ l, aeval 𝓒.x 𝓒.Q * 𝓒.δ (𝓒.b l) = ∑ a, aeval 𝓒.x (𝓒.e (some l) a) * 𝓒.b a :=
    fun l => 𝓒.eval_fderiv_eq_sum (some l)
  have h1 := congrArg 𝓒.δ hσ
  simp only [Derivation.leibniz, map_sum, smul_eq_mul, hd] at h1
  have hs1 : ∑ a, (aeval 𝓒.x (P a) * 𝓒.δ (𝓒.b a) +
      𝓒.b a * (aeval 𝓒.x (derivative (P a)) * algebraMap F K 𝓒.ε)) =
      (∑ a, aeval 𝓒.x (P a) * 𝓒.δ (𝓒.b a)) +
        (∑ a, aeval 𝓒.x (derivative (P a)) * 𝓒.b a) * algebraMap F K 𝓒.ε := by
    rw [Finset.sum_add_distrib, Finset.sum_mul]
    congr 1
    exact Finset.sum_congr rfl fun _ _ => by ring
  rw [hs1] at h1
  have hl : ∀ l, aeval 𝓒.x 𝓒.Q * (aeval 𝓒.x (P l) * 𝓒.δ (𝓒.b l)) =
      ∑ a, aeval 𝓒.x (P l) * aeval 𝓒.x (𝓒.e (some l) a) * 𝓒.b a := by
    intro l
    rw [mul_left_comm, he l, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring
  have hR : ∑ a, aeval 𝓒.x (𝓒.multiplication_table_coordinate P a) * 𝓒.b a =
      algebraMap F K 𝓒.ε * aeval 𝓒.x 𝓒.Q * (∑ a, aeval 𝓒.x (derivative (P a)) * 𝓒.b a) -
        algebraMap F K 𝓒.ε * aeval 𝓒.x (derivative 𝓒.Q) * (∑ a, aeval 𝓒.x (P a) * 𝓒.b a) +
        aeval 𝓒.x 𝓒.Q * ∑ a, aeval 𝓒.x (P a) * 𝓒.δ (𝓒.b a) := by
    rw [Finset.mul_sum (a := aeval 𝓒.x 𝓒.Q), Finset.sum_congr rfl fun l _ => hl l,
      Finset.sum_comm (f := fun l a => aeval 𝓒.x (P l) * aeval 𝓒.x (𝓒.e (some l) a) * 𝓒.b a),
      Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    simp only [PolynomialMultiplicationTable.multiplication_table_coordinate, map_add, map_mul, map_sub, map_sum, aeval_C]
    rw [add_mul, Finset.sum_mul]
    ring
  rw [hR, map_mul]
  linear_combination aeval 𝓒.x 𝓒.Q * h1 -
    (aeval 𝓒.x (derivative 𝓒.Q) * algebraMap F K 𝓒.ε) * hσ

def PolynomialMultiplicationTable.auxiliary_difference_polynomial {M n c : ℕ} {A : ℝ} (𝓒 : PolynomialMultiplicationTable F K M n c A)
    (P P' : Fin M → F[X]) (a : Fin M) : F[X] :=
  ∑ l, ∑ l', P l * P' l' * 𝓒.T l l' a

theorem PolynomialMultiplicationTable.basis_expansion_mul {M n c : ℕ} {A : ℝ} (𝓒 : PolynomialMultiplicationTable F K M n c A)
    (P P' : Fin M → F[X]) :
    (∑ a, aeval 𝓒.x (P a) * 𝓒.b a) * (∑ a, aeval 𝓒.x (P' a) * 𝓒.b a) =
      ∑ a, aeval 𝓒.x (𝓒.auxiliary_difference_polynomial P P' a) * 𝓒.b a := by
  calc _ = ∑ l, ∑ l', aeval 𝓒.x (P l) * aeval 𝓒.x (P' l') * (𝓒.b l * 𝓒.b l') := by
        rw [Finset.sum_mul_sum]
        exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
    _ = ∑ l, ∑ l', ∑ a,
          aeval 𝓒.x (P l) * aeval 𝓒.x (P' l') * aeval 𝓒.x (𝓒.T l l' a) * 𝓒.b a := by
        refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun l' _ => ?_
        rw [𝓒.mul_eq, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring
    _ = ∑ l, ∑ a, ∑ l',
          aeval 𝓒.x (P l) * aeval 𝓒.x (P' l') * aeval 𝓒.x (𝓒.T l l' a) * 𝓒.b a :=
        Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    _ = ∑ a, ∑ l, ∑ l',
          aeval 𝓒.x (P l) * aeval 𝓒.x (P' l') * aeval 𝓒.x (𝓒.T l l' a) * 𝓒.b a :=
        Finset.sum_comm
    _ = _ := by simp only [PolynomialMultiplicationTable.auxiliary_difference_polynomial, map_sum, map_mul, Finset.sum_mul]

def PolynomialMultiplicationTable.product_coordinate {M n c : ℕ} {A : ℝ} (𝓒 : PolynomialMultiplicationTable F K M n c A)
    (P P' : Fin M → F[X]) (a : Fin M) : F[X] :=
  𝓒.auxiliary_difference_polynomial P (𝓒.multiplication_table_coordinate P') a - 𝓒.auxiliary_difference_polynomial P' (𝓒.multiplication_table_coordinate P) a

theorem PolynomialMultiplicationTable.eval_product_coordinates {M n c : ℕ} {A : ℝ} (𝓒 : PolynomialMultiplicationTable F K M n c A)
    (σ σ' : K) (P P' : Fin M → F[X])
    (hσ : aeval 𝓒.x 𝓒.Q * σ = ∑ a, aeval 𝓒.x (P a) * 𝓒.b a)
    (hσ' : aeval 𝓒.x 𝓒.Q * σ' = ∑ a, aeval 𝓒.x (P' a) * 𝓒.b a) :
    aeval 𝓒.x (𝓒.Q * 𝓒.Q * 𝓒.Q) * (σ * 𝓒.δ σ' - σ' * 𝓒.δ σ) =
      ∑ a, aeval 𝓒.x (𝓒.product_coordinate P P' a) * 𝓒.b a := by
  have e1 := 𝓒.basis_expansion_mul P (𝓒.multiplication_table_coordinate P')
  have e2 := 𝓒.basis_expansion_mul P' (𝓒.multiplication_table_coordinate P)
  rw [← hσ, ← 𝓒.denominator_sq_mul_delta_eq_sum σ' P' hσ'] at e1
  rw [← hσ', ← 𝓒.denominator_sq_mul_delta_eq_sum σ P hσ] at e2
  simp only [PolynomialMultiplicationTable.product_coordinate, map_sub, sub_mul, Finset.sum_sub_distrib, ← e1, ← e2,
    map_mul]
  ring

theorem has_degree_height_bounds.degree_height_bounds_weaken {p : F[X]} {n c β : ℕ} {A : ℝ} (hA : 1 ≤ A) (hc : c ≤ β)
    (hp : has_degree_height_bounds n (c * A) p) : has_degree_height_bounds (1 * n) (((1 * β ^ 1 : ℕ) : ℝ) * A) p :=
  hp.mono (by omega) (mul_le_mul_of_nonneg_right (by exact_mod_cast (by simpa using hc))
    (by linarith))

theorem PolynomialMultiplicationTable.decode_assignment_bounds {M n c : ℕ} {A : ℝ} (𝓒 : PolynomialMultiplicationTable F K M n c A) (hA : 1 ≤ A)
    (i : Option (Fin M)) (l a : Fin M) :
    has_degree_height_bounds (2 * n) (((10 * (M + n + c + 2) ^ 3 : ℕ) : ℝ) * A) (𝓒.decode_assignment i l a) := by
  have hβ : 1 ≤ M + n + c + 2 := by omega
  have h := has_degree_height_bounds.degree_height_bounds_step (β := M + n + c + 2) Finset.univ
    (fun a' => 𝓒.e i a' * 𝓒.T l a' a) hA (by simp; omega) hβ
    (fun a' _ => has_degree_height_bounds.degree_height_bounds_mul_1 hA (by omega) hβ ((𝓒.basis_bound i a').degree_height_bounds_weaken hA (by omega))
      ((𝓒.transition_bound l a' a).degree_height_bounds_weaken hA (by omega)))
  exact h.polynomial_bounds_mono hA (by omega) (by norm_num) (by norm_num) hβ

theorem PolynomialMultiplicationTable.basis_coefficient_degree_height_bound {M n c : ℕ} {A : ℝ} (𝓒 : PolynomialMultiplicationTable F K M n c A) (hA : 1 ≤ A)
    {P : Fin M → F[X]} {j K k : ℕ} (hk : 3 ≤ k)
    (hP : ∀ a, has_degree_height_bounds (j * n) (((K * (M + n + c + 2) ^ k : ℕ) : ℝ) * A) (P a))
    (i : Option (Fin M)) (a : Fin M) :
    has_degree_height_bounds ((j + 2) * n)
      (((((j + 2 + 1) * (K + 10 + 1) + 1) * (M + n + c + 2) ^ (k + 1 + 1) : ℕ) : ℝ) * A)
      (𝓒.con_101 P i a) := by
  have hβ : 1 ≤ M + n + c + 2 := by omega
  exact has_degree_height_bounds.degree_height_bounds_step (β := M + n + c + 2) Finset.univ _ hA (by simp; omega) hβ
    (fun a₁ _ => has_degree_height_bounds.degree_height_bounds_mul_1 hA (by omega) hβ (hP a₁)
      ((𝓒.decode_assignment_bounds hA i a₁ a).polynomial_bounds_mono hA le_rfl le_rfl hk hβ))

theorem PolynomialMultiplicationTable.degree_height_bounds_coordinates {M n c : ℕ} {A : ℝ} (𝓒 : PolynomialMultiplicationTable F K M n c A)
    (hA : 1 ≤ A) {P : Fin M → F[X]} (hP : ∀ a, has_degree_height_bounds n (c * A) (P a)) (a : Fin M) :
    has_degree_height_bounds (2 * n) (((54 * (M + n + c + 2) ^ 3 : ℕ) : ℝ) * A) (𝓒.multiplication_table_coordinate P a) := by
  have hβ : 1 ≤ M + n + c + 2 := by omega
  have hn : n ≤ M + n + c + 2 := by omega
  have hc : c ≤ M + n + c + 2 := by omega
  have hP1 := fun a => (hP a).degree_height_bounds_weaken hA hc
  have has_maximal_galois_displacement := 𝓒.scaled_extension_bound.degree_height_bounds_weaken hA hc
  have weighted_value_condition := has_maximal_galois_displacement.polynomial_bounds_mono hA le_rfl (le_refl 1) (show 1 ≤ 2 by norm_num) hβ
  have BinaryPolynomial_1 := (hP1 a).polynomial_bounds_mono hA le_rfl (le_refl 1) (show 1 ≤ 2 by norm_num) hβ
  have bounded_bilinear_relation_complexity := ((hP1 a).derivative_degree_height_bounds hA hn hβ).polynomial_bounds_mono hA le_rfl (le_refl 2) (le_refl 2) hβ
  have theta_relation_value := (has_maximal_galois_displacement.derivative_degree_height_bounds hA hn hβ).polynomial_bounds_mono hA le_rfl (le_refl 2) (le_refl 2) hβ
  have m1 := (has_degree_height_bounds.degree_height_bounds_mul_1 hA hn hβ weighted_value_condition bounded_bilinear_relation_complexity).polynomial_bounds_mono hA (d' := 2 * n) (K' := 12) (k' := 3)
    (by omega) (by norm_num) (by norm_num) hβ
  have dot_product_singleton_words := (has_degree_height_bounds.degree_height_bounds_mul_1 hA hn hβ theta_relation_value BinaryPolynomial_1).polynomial_bounds_mono hA (d' := 2 * n) (K' := 12) (k' := 3)
    (by omega) (by norm_num) (by norm_num) hβ
  have A1 := has_degree_height_bounds.degree_height_bounds_sign_mul 𝓒.ε_eq (has_degree_height_bounds.degree_height_bounds_sub_1 hA hβ m1 dot_product_singleton_words)
  have A2 := (has_degree_height_bounds.degree_height_bounds_step (β := M + n + c + 2) Finset.univ
    (fun l => P l * 𝓒.e (some l) a) hA (by simp; omega) hβ
    (fun l _ => has_degree_height_bounds.degree_height_bounds_mul_1 hA hn hβ (hP1 l)
      ((𝓒.basis_bound (some l) a).degree_height_bounds_weaken hA hc))).polynomial_bounds_mono hA (d' := 2 * n) (K' := 12 * 2 + 2)
        (k' := 3) (by omega) (by norm_num) (by norm_num) hβ
  have h := has_degree_height_bounds.degree_height_bounds_sub_1 hA hβ A1 (degree_height_bounds_neg A2)
  simp only [PolynomialMultiplicationTable.multiplication_table_coordinate]
  rw [← sub_neg_eq_add]
  exact h.polynomial_bounds_mono hA le_rfl (by norm_num) le_rfl hβ

theorem PolynomialMultiplicationTable.degree_height_bounds_product_coordinates {M n c : ℕ} {A : ℝ} (𝓒 : PolynomialMultiplicationTable F K M n c A)
    (hA : 1 ≤ A) {P P' : Fin M → F[X]} (hP : ∀ a, has_degree_height_bounds n (c * A) (P a))
    (hP' : ∀ a, has_degree_height_bounds n (c * A) (P' a)) (a : Fin M) :
    has_degree_height_bounds (4 * n) (((2266 * (M + n + c + 2) ^ 7 : ℕ) : ℝ) * A) (𝓒.product_coordinate P P' a) := by
  have hβ : 1 ≤ M + n + c + 2 := by omega
  have hn : n ≤ M + n + c + 2 := by omega
  have hc : c ≤ M + n + c + 2 := by omega
  have hmul : ∀ {R R' : Fin M → F[X]}, (∀ a, has_degree_height_bounds n (c * A) (R a)) →
      (∀ a, has_degree_height_bounds n (c * A) (R' a)) →
      has_degree_height_bounds (4 * n) (((1132 * (M + n + c + 2) ^ 7 : ℕ) : ℝ) * A)
        (𝓒.auxiliary_difference_polynomial R (𝓒.multiplication_table_coordinate R') a) := by
    intro R R' hR hR'
    have h := has_degree_height_bounds.degree_height_bounds_step (β := M + n + c + 2) Finset.univ _ hA (by simp; omega) hβ
      (fun l _ => has_degree_height_bounds.degree_height_bounds_step (β := M + n + c + 2) Finset.univ _ hA (by simp; omega) hβ
        (fun l' _ => has_degree_height_bounds.degree_height_bounds_mul_1 hA hn hβ
          ((has_degree_height_bounds.degree_height_bounds_mul_1 hA hn hβ
            (((hR l).degree_height_bounds_weaken hA hc).polynomial_bounds_mono hA le_rfl (le_refl 1) (show 1 ≤ 3 by norm_num) hβ)
            (𝓒.degree_height_bounds_coordinates hA hR' l')).polynomial_bounds_mono hA (d' := 3 * n) (K' := 224) (k' := 4)
              (by omega) (by norm_num) (by norm_num) hβ)
          (((𝓒.transition_bound l l' a).degree_height_bounds_weaken hA hc).polynomial_bounds_mono hA le_rfl (le_refl 1)
            (show 1 ≤ 4 by norm_num) hβ)))
    exact h.polynomial_bounds_mono hA (by omega) (by norm_num) (by norm_num) hβ
  exact (has_degree_height_bounds.degree_height_bounds_sub_1 hA hβ (hmul hP hP') (hmul hP' hP)).polynomial_bounds_mono hA le_rfl (by norm_num)
    le_rfl hβ

theorem pow_mul_linear_bound_mono {S c' Z : ℕ} {A : ℝ} (hA : 1 ≤ A) (hS : S ≤ Z + 2) (hc : c' ≤ Z) :
    ((S ^ S : ℕ) : ℝ) * (1 + (c' : ℝ) * A) ≤ (((Z + 2) ^ (Z + 2) : ℕ) : ℝ) * (1 + (Z : ℝ) * A) := by
  have h1 : S ^ S ≤ (Z + 2) ^ (Z + 2) :=
    (Nat.pow_le_pow_left hS S).trans (Nat.pow_le_pow_right (by omega) hS)
  have h2 : (c' : ℝ) * A ≤ (Z : ℝ) * A :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast hc) (by linarith)
  have h3 : (0 : ℝ) ≤ (c' : ℝ) * A := mul_nonneg (Nat.cast_nonneg _) (by linarith)
  exact mul_le_mul (by exact_mod_cast h1) (by linarith) (by linarith) (by positivity)

theorem linear_size_le_power {M n β : ℕ} (hM : M + 1 ≤ β) (hn : n ≤ β) (h_le_7790 : 3 ≤ β) :
    2 * (2 * n) ≤ β ^ 20 ∧
      M * (3 * (2 * n) + 1) + M * (M + 1) * (2 * (2 * n) + 1) + 2 ≤ β ^ 20 + 2 ∧
      β ^ 6 ≤ β ^ 20 := by
  have hβ : 1 ≤ β := by omega
  have h_loc_7572 : 32 ≤ β ^ 17 := le_trans (by norm_num) (Nat.pow_le_pow_left h_le_7790 17)
  have int_109 : 32 * β ^ 3 ≤ β ^ 20 := by
    have := Nat.mul_le_mul_right (β ^ 3) h_loc_7572
    rwa [← pow_add] at this
  have hb1 : β ≤ β ^ 3 := by
    calc β = β ^ 1 := (pow_one _).symm
      _ ≤ _ := Nat.pow_le_pow_right hβ (by norm_num)
  have hb2 : β * β ≤ β ^ 3 := by
    calc β * β = β ^ 2 := by ring
      _ ≤ _ := Nat.pow_le_pow_right hβ (by norm_num)
  have h1 : M * (3 * (2 * n) + 1) ≤ β * (7 * β) := Nat.mul_le_mul (by omega) (by omega)
  have h2 : M * (M + 1) * (2 * (2 * n) + 1) ≤ β * β * (5 * β) :=
    Nat.mul_le_mul (Nat.mul_le_mul (by omega) hM) (by omega)
  have h3 : β * β * (5 * β) = 5 * β ^ 3 := by ring
  have h4 : β * (7 * β) = 7 * (β * β) := by ring
  refine ⟨by linarith, by linarith, Nat.pow_le_pow_right hβ (by norm_num)⟩

theorem product_size_le_power {M n β : ℕ} (hM : M + 1 ≤ β) (hn : n ≤ β) (h_le_7790 : 3 ≤ β) :
    2 * (6 * n) ≤ β ^ 20 ∧
      M * (3 * (6 * n) + 1) + M * ((M + 1) * ((M + 1) * (M + 1))) * (2 * (6 * n) + 1) + 2 ≤
        β ^ 20 + 2 ∧ β ^ 15 ≤ β ^ 20 := by
  have hβ : 1 ≤ β := by omega
  have h_lt_190 : 32 ≤ β ^ 15 := le_trans (by norm_num) (Nat.pow_le_pow_left h_le_7790 15)
  have int_109 : 32 * β ^ 5 ≤ β ^ 20 := by
    have := Nat.mul_le_mul_right (β ^ 5) h_lt_190
    rwa [← pow_add] at this
  have hb1 : β ≤ β ^ 5 := by
    calc β = β ^ 1 := (pow_one _).symm
      _ ≤ _ := Nat.pow_le_pow_right hβ (by norm_num)
  have hb2 : β * β ≤ β ^ 5 := by
    calc β * β = β ^ 2 := by ring
      _ ≤ _ := Nat.pow_le_pow_right hβ (by norm_num)
  have h1 : M * (3 * (6 * n) + 1) ≤ β * (19 * β) := Nat.mul_le_mul (by omega) (by omega)
  have h2 : M * ((M + 1) * ((M + 1) * (M + 1))) * (2 * (6 * n) + 1) ≤
      β * (β * (β * β)) * (13 * β) :=
    Nat.mul_le_mul (Nat.mul_le_mul (by omega) (Nat.mul_le_mul hM (Nat.mul_le_mul hM hM)))
      (by omega)
  have h3 : β * (β * (β * β)) * (13 * β) = 13 * β ^ 5 := by ring
  have h4 : β * (19 * β) = 19 * (β * β) := by ring
  refine ⟨by linarith, by linarith, Nat.pow_le_pow_right hβ (by norm_num)⟩

theorem PolynomialMultiplicationTable.bounded_basis_expansion (hS : linear_system_solution_height_spec) {M n c : ℕ} {A : ℝ}
    (𝓒 : PolynomialMultiplicationTable F K M n c A) (hA : 1 ≤ A) (hM : 0 < M) (σ : K) (h_loc_8188 : Fin M → F[X])
    (hfσ : aeval 𝓒.x 𝓒.Q * σ = ∑ a, aeval 𝓒.x (h_loc_8188 a) * 𝓒.b a)
    (log_height_le_of_size_bound : ∀ a, has_degree_height_bounds n (c * A) (h_loc_8188 a)) (hex : ∃ n' h', bounded_linear_representation F 𝓒.x 𝓒.b n' h' 𝓒.v σ) :
    bounded_linear_representation F 𝓒.x 𝓒.b (dedekind_ideal_condition_holds_4 M n c)
      ((((dedekind_ideal_condition_holds_4 M n c + 2) ^ (dedekind_ideal_condition_holds_4 M n c + 2) : ℕ) : ℝ) *
        (1 + dedekind_ideal_condition_holds_4 M n c * A)) 𝓒.v σ := by
  have h_le_7790 : 3 ≤ M + n + c + 2 := by omega
  have hc : c ≤ M + n + c + 2 := by omega
  obtain ⟨n', h', C', -, hfC⟩ := hex
  have hgl := integral_specialization_height_estimate hS 𝓒.x 𝓒.b 𝓒.indep hM 𝓒.v none rfl σ 𝓒.Q 𝓒.q_ne_zero_1 𝓒.decode_assignment h_loc_8188 (2 * n)
    ((M + n + c + 2) ^ 6) A hA
    ((𝓒.scaled_extension_bound.degree_height_bounds_weaken hA hc).degree_height_bounds_of_power_le hA (by omega) (by norm_num) (by norm_num) h_le_7790)
    (fun i l a => (𝓒.decode_assignment_bounds hA i l a).degree_height_bounds_of_power_le hA le_rfl (by norm_num) (by norm_num) h_le_7790)
    (fun a => ((log_height_le_of_size_bound a).degree_height_bounds_weaken hA hc).degree_height_bounds_of_power_le hA (by omega) (by norm_num) (by norm_num) h_le_7790)
    𝓒.multiplication_table_eval hfσ ⟨C', hfC⟩
  obtain ⟨hd, hs, abv_100⟩ := linear_size_le_power (M := M) (n := n) (β := M + n + c + 2) (by omega) (by omega)
    h_le_7790
  refine hgl.mono hd (pow_mul_linear_bound_mono hA ?_ abv_100)
  simpa only [Fintype.card_option, Fintype.card_fin, dedekind_ideal_condition_holds_4] using hs

theorem PolynomialMultiplicationTable.denominator_mul_basis_expansion (hS : linear_system_solution_height_spec) {M n c : ℕ} {A : ℝ}
    (𝓒 : PolynomialMultiplicationTable F K M n c A) (hA : 1 ≤ A) (hM : 0 < M) (σ σ' : K) (h_loc_8188 h_arg_14619 : Fin M → F[X])
    (hfσ : aeval 𝓒.x 𝓒.Q * σ = ∑ a, aeval 𝓒.x (h_loc_8188 a) * 𝓒.b a)
    (h_arg_10273 : aeval 𝓒.x 𝓒.Q * σ' = ∑ a, aeval 𝓒.x (h_arg_14619 a) * 𝓒.b a)
    (log_height_le_of_size_bound : ∀ a, has_degree_height_bounds n (c * A) (h_loc_8188 a)) (hsz' : ∀ a, has_degree_height_bounds n (c * A) (h_arg_14619 a))
    (hex : ∃ n' h', bounded_linear_representation F 𝓒.x 𝓒.b n' h' (triple_coordinate 𝓒.v) (σ * 𝓒.δ σ' - σ' * 𝓒.δ σ)) :
    bounded_linear_representation F 𝓒.x 𝓒.b (dedekind_ideal_condition_holds_4 M n c)
      ((((dedekind_ideal_condition_holds_4 M n c + 2) ^ (dedekind_ideal_condition_holds_4 M n c + 2) : ℕ) : ℝ) *
        (1 + dedekind_ideal_condition_holds_4 M n c * A)) (triple_coordinate 𝓒.v) (σ * 𝓒.δ σ' - σ' * 𝓒.δ σ) := by
  have h_le_7790 : 3 ≤ M + n + c + 2 := by omega
  have hβ : 1 ≤ M + n + c + 2 := by omega
  have hn : n ≤ M + n + c + 2 := by omega
  have hc : c ≤ M + n + c + 2 := by omega
  obtain ⟨n', h', C', -, hfC⟩ := hex
  have bracket_quadratic_form_le := 𝓒.scaled_extension_bound.degree_height_bounds_weaken hA hc
  have definable_formula_exists_arrays := (has_degree_height_bounds.degree_height_bounds_mul_1 hA hn hβ bracket_quadratic_form_le bracket_quadratic_form_le).polynomial_bounds_mono hA (d' := 2 * n) (K' := 9) (k' := 2)
    (by omega) (by norm_num) (by norm_num) hβ
  have eva_104 := has_degree_height_bounds.degree_height_bounds_mul_1 hA hn hβ definable_formula_exists_arrays
    (bracket_quadratic_form_le.polynomial_bounds_mono hA le_rfl (le_refl 1) (show 1 ≤ 2 by norm_num) hβ)
  have specialize_rename_eq_aeval : ∀ i l a, has_degree_height_bounds (6 * n) ((((M + n + c + 2) ^ 15 : ℕ) : ℝ) * A) (𝓒.indexed_polynomial_row i l a) := by
    intro i l a
    have s2 := 𝓒.basis_coefficient_degree_height_bound hA (le_refl 3) (fun a => 𝓒.decode_assignment_bounds hA i.1 l a) i.2.1
    have mul_vec_eq_zero_of_det_ne_zero := 𝓒.basis_coefficient_degree_height_bound hA (by norm_num) s2 i.2.2 a
    exact mul_vec_eq_zero_of_det_ne_zero.degree_height_bounds_of_power_le hA (by omega) (by norm_num) (by norm_num) h_le_7790
  have hgl := integral_specialization_height_estimate hS 𝓒.x 𝓒.b 𝓒.indep hM (triple_coordinate 𝓒.v) (none, none, none)
    (by simp [triple_coordinate, PolynomialMultiplicationTable.v]) (σ * 𝓒.δ σ' - σ' * 𝓒.δ σ) (𝓒.Q * 𝓒.Q * 𝓒.Q)
    (mul_ne_zero (mul_ne_zero 𝓒.q_ne_zero_1 𝓒.q_ne_zero_1) 𝓒.q_ne_zero_1) 𝓒.indexed_polynomial_row (𝓒.product_coordinate h_loc_8188 h_arg_14619) (6 * n)
    ((M + n + c + 2) ^ 15) A hA
    (eva_104.degree_height_bounds_of_power_le hA (by omega) (by norm_num) (by norm_num) h_le_7790) specialize_rename_eq_aeval
    (fun a => (𝓒.degree_height_bounds_product_coordinates hA log_height_le_of_size_bound hsz' a).degree_height_bounds_of_power_le hA (by omega) (by norm_num)
      (by norm_num) h_le_7790)
    𝓒.eval_polynomial_row (𝓒.eval_product_coordinates σ σ' h_loc_8188 h_arg_14619 hfσ h_arg_10273) ⟨C', hfC⟩
  obtain ⟨hd, hs, h_lt_190⟩ := product_size_le_power (M := M) (n := n) (β := M + n + c + 2) (by omega)
    (by omega) h_le_7790
  refine hgl.mono hd (pow_mul_linear_bound_mono hA ?_ h_lt_190)
  simpa only [Fintype.card_prod, Fintype.card_option, Fintype.card_fin, dedekind_ideal_condition_holds_4] using hs

end DifferentialCoordinateSystem

end Corollaries_1.Curves_1.NumberFieldSubextension_1
