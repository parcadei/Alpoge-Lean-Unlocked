import Mathlib

set_option autoImplicit false
namespace finite_scale_index.LT.R
open Matrix Finset

def log_discr_le_finrank_sq_mul_sum_log_primes : List (List ℤ) :=
  [[1,0,0,0,0,0,0],[0,1,0,0,0,0,0],[0,0,1,0,0,0,0],[0,0,0,1,0,0,0],[0,0,0,0,1,0,0],[0,0,0,0,0,1,0],[0,0,0,0,0,0,1],
   [1,0,1,0,0,0,0],[0,1,0,1,0,0,0],[0,0,1,1,0,0,0],[0,0,0,1,1,0,0],[0,0,0,0,1,1,0],[0,0,0,0,0,1,1],[1,0,1,1,0,0,0],
   [0,1,1,1,0,0,0],[0,1,0,1,1,0,0],[0,0,1,1,1,0,0],[0,0,0,1,1,1,0],[0,0,0,0,1,1,1],[1,1,1,1,0,0,0],[1,0,1,1,1,0,0],
   [0,1,1,1,1,0,0],[0,1,0,1,1,1,0],[0,0,1,1,1,1,0],[0,0,0,1,1,1,1],[1,1,1,1,1,0,0],[1,0,1,1,1,1,0],[0,1,1,2,1,0,0],
   [0,1,1,1,1,1,0],[0,1,0,1,1,1,1],[0,0,1,1,1,1,1],[1,1,1,2,1,0,0],[1,1,1,1,1,1,0],[1,0,1,1,1,1,1],[0,1,1,2,1,1,0],
   [0,1,1,1,1,1,1],[1,1,2,2,1,0,0],[1,1,1,2,1,1,0],[1,1,1,1,1,1,1],[0,1,1,2,2,1,0],[0,1,1,2,1,1,1],[1,1,2,2,1,1,0],
   [1,1,1,2,2,1,0],[1,1,1,2,1,1,1],[0,1,1,2,2,1,1],[1,1,2,2,2,1,0],[1,1,2,2,1,1,1],[1,1,1,2,2,1,1],[0,1,1,2,2,2,1],
   [1,1,2,3,2,1,0],[1,1,2,2,2,1,1],[1,1,1,2,2,2,1],[1,2,2,3,2,1,0],[1,1,2,3,2,1,1],[1,1,2,2,2,2,1],[1,2,2,3,2,1,1],
   [1,1,2,3,2,2,1],[1,2,2,3,2,2,1],[1,1,2,3,3,2,1],[1,2,2,3,3,2,1],[1,2,2,4,3,2,1],[1,2,3,4,3,2,1],[2,2,3,4,3,2,1]]
def pm (L : List (List ℤ)) : List (List ℤ) := L ++ L.map (·.map Neg.neg)
def aeval_mem_span_of_quotient_span (n : ℕ) (l : List ℤ) : Fin n → ℤ := fun i => l.getD i 0
def det_eq_vandermonde_sum : List ℤ → List ℤ → ℤ
  | a :: l, b :: m => a * b + det_eq_vandermonde_sum l m
  | _, _ => 0
def mem_of_coordinate_extension : ℕ → List (List ℤ)
  | 0 => [[]]
  | n + 1 => (mem_of_coordinate_extension n).flatMap fun l => [-1 :: l, 0 :: l, 1 :: l]
theorem list_of_fn_coordinates {n : ℕ} (x : Fin n → ℤ) : aeval_mem_span_of_quotient_span n (List.ofFn x) = x := funext fun i => by simp [aeval_mem_span_of_quotient_span]
theorem list_evaluation_eq_dot_product {n : ℕ} (l : List ℤ) (x : Fin n → ℤ) : det_eq_vandermonde_sum l (List.ofFn x) = aeval_mem_span_of_quotient_span n l ⬝ᵥ x := by
  induction n generalizing l with
  | zero => cases l <;> rfl
  | succ n i => cases l <;> simp [det_eq_vandermonde_sum, aeval_mem_span_of_quotient_span, dotProduct, Fin.sum_univ_succ, i]
theorem ternary_list_mem_enumeration {n : ℕ} (x : Fin n → ℤ) (h : ∀ i, -1 ≤ x i ∧ x i ≤ 1) : List.ofFn x ∈ mem_of_coordinate_extension n := by
  induction n with
  | zero => simp [mem_of_coordinate_extension]
  | succ n i =>
    refine List.mem_flatMap.2 ⟨_, i (fun j => x j.succ) fun j => h _, ?_⟩
    have := h 0
    simp only [List.ofFn_succ, List.mem_cons, List.cons.injEq, and_true]
    omega
structure RootEnumerationCertificate {n : ℕ} (M : Matrix (Fin n) (Fin n) ℤ) (L : List (List ℤ)) (g : ℤ) (d : ℕ) : Prop where
  nd : L.Nodup ∧ ∀ l ∈ L, List.ofFn (aeval_mem_span_of_quotient_span n l) = l ∧ aeval_mem_span_of_quotient_span n l ⬝ᵥ M *ᵥ aeval_mem_span_of_quotient_span n l = 2
  one : ∀ i, List.ofFn (Pi.single i 1 : Fin n → ℤ) ∈ L
  cusp_norm_bounds : ∀ l ∈ L, ∀ i, List.ofFn (aeval_mem_span_of_quotient_span n l - Pi.single i ((aeval_mem_span_of_quotient_span n l ᵥ* M) i)) ∈ L
  scaled_mul_mem_filtration : ∀ i j, (L.map fun l => (aeval_mem_span_of_quotient_span n l ᵥ* M) i * aeval_mem_span_of_quotient_span n l j).sum = if i = j then g else 0
  min : ∀ x ∈ mem_of_coordinate_extension n, (∀ l ∈ L, -1 ≤ det_eq_vandermonde_sum l x ∧ det_eq_vandermonde_sum l x ≤ 1) → x = List.replicate n 0 ∨ L.countP (det_eq_vandermonde_sum · x = 1) = d
def PadicLieComparison := pm log_discr_le_finrank_sq_mul_sum_log_primes
def mv_polynomial_continuity_condition := pm ((log_discr_le_finrank_sq_mul_sum_log_primes.filter (·.getD 6 0 = 0)).map (·.take 6))
theorem e_seven_root_enumeration : RootEnumerationCertificate CartanMatrix.E₇ PadicLieComparison 36 27 ∧ PadicLieComparison.length = 126 :=
  ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩, by decide +kernel⟩
theorem e_six_root_enumeration : RootEnumerationCertificate CartanMatrix.E₆ mv_polynomial_continuity_condition 24 16 ∧ mv_polynomial_continuity_condition.length = 72 :=
  ⟨⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩, by decide +kernel⟩

def integral_matrix_polynomial_bound (n : ℕ) : Matrix (Fin (n + 3)) (Fin (n + 3)) ℤ := of fun a => Pi.single ⟨min a (n + 1), by omega⟩ 1 +
  Pi.single ⟨min (a + 1) (n + 2), by omega⟩ (if a.1 = n + 2 then 1 else -1)
theorem row_mul_eq_single_sub (n : ℕ) : CartanMatrix.D (n + 3) = integral_matrix_polynomial_bound n * (integral_matrix_polynomial_bound n)ᵀ ∧
    ∀ i j, (∃ v, v ᵥ* integral_matrix_polynomial_bound n = Pi.single i 1 + Pi.single j 1) ∧ ∃ v, v ᵥ* integral_matrix_polynomial_bound n = Pi.single i 1 - Pi.single j 1 := by
  let M := integral_matrix_polynomial_bound n
  let Λ := LinearMap.range M.vecMulLinear
  have r : ∀ a, M a ∈ Λ := fun a => ⟨Pi.single a 1, single_one_vecMul a M⟩
  have s : ∀ i, Pi.single 0 1 - Pi.single i 1 ∈ Λ := fun i => by
    induction i using Fin.induction with
    | zero => simp
    | succ i h =>
      convert add_mem h (r i.castSucc) using 1
      ext j
      have := i.2
      simp only [M, integral_matrix_polynomial_bound, of_apply, Pi.add_apply, Pi.sub_apply, Pi.single_apply, Fin.ext_iff, Fin.val_succ, Fin.val_castSucc]
      split_ifs <;> omega
  refine ⟨Matrix.ext fun a b => ?_, fun i j => ⟨(?_ : _ ∈ Λ), (?_ : _ ∈ Λ)⟩⟩
  · change _ = (_ + _) ⬝ᵥ M b
    simp only [M, integral_matrix_polynomial_bound, CartanMatrix.D, add_dotProduct, single_dotProduct, of_apply, Pi.add_apply, Pi.single_apply, Fin.ext_iff]
    split_ifs <;> omega
  · convert sub_mem (add_mem (r (Fin.last _)) (add_mem (s ⟨n + 1, by omega⟩) (s (Fin.last _)))) (add_mem (s i) (s j)) using 1
    rw [show M (Fin.last _) = Pi.single ⟨n + 1, by omega⟩ 1 + Pi.single (Fin.last _) 1 from funext fun j => by simp [M, integral_matrix_polynomial_bound, Fin.last]]
    abel
  convert sub_mem (s j) (s i) using 1
  abel

end finite_scale_index.LT.R
