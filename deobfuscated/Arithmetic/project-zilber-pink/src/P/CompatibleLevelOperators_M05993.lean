import P.IntegralLieBracketBasis_M19799

set_option autoImplicit false
noncomputable section
namespace PolynomialMethods.growth_subalgebra
open Matrix finite_scale_index
variable {n N l l₀ R t d e k : ℕ} {x y : ℤ}

def Sc (R : ℕ) (L : IntegralLieBracket n) : Prop := n ≤ R ∧ ∀ i a b, |L.c i a b| ≤ R
def CompatibleLevelOperators (R k : ℕ) : ℕ := R ^ R ^ k
def SeparatingRingProjections (t d : ℕ) (x : ℤ) : Prop := x.natAbs ≤ t ^ d
theorem SeparatingRingProjections.mul (a : SeparatingRingProjections t d x) (b : SeparatingRingProjections t e y) : SeparatingRingProjections t (d + e) (x * y) := by rw [SeparatingRingProjections, Int.natAbs_mul, pow_add]; exact Nat.mul_le_mul a b
theorem SeparatingRingProjections.le (a : SeparatingRingProjections t d x) (h : 99 ≤ t) (b : d ≤ e := by omega) : SeparatingRingProjections t e x := a.trans (Nat.pow_le_pow_right (by omega) b)
theorem SeparatingRingProjections.fg_adjoin_and_is_transcendence_basis (a : SeparatingRingProjections t d x) (h : 99 ≤ t) (b : SeparatingRingProjections t d y) : SeparatingRingProjections t (d + 1) (x - y) :=
  (Int.natAbs_sub_le _ _).trans ((add_le_add a b).trans (by rw [pow_succ]; nlinarith [Nat.zero_le (t ^ d)]))
theorem separating_projections_zero : SeparatingRingProjections t d 0 := Nat.zero_le _
theorem separating_projections_of_large_parameter (h : 99 ≤ t) : SeparatingRingProjections t d 1 := Nat.one_le_pow _ _ (by omega)
theorem separating_sum {ι : Type} [Fintype ι] {f : ι → ℤ} (c : Fintype.card ι ≤ t) (a : ∀ i, SeparatingRingProjections t d (f i)) : SeparatingRingProjections t (d + 1) (∑ i, f i) :=
  (Int.natAbs_sum_le _ _).trans ((Finset.sum_le_card_nsmul _ _ _ fun i _ => a i).trans (by
    rw [pow_succ', smul_eq_mul]; exact Nat.mul_le_mul_right _ c))
theorem separating_prod {ι : Type} {s : Finset ι} {f : ι → ℤ} (a : ∀ i, SeparatingRingProjections t d (f i)) : SeparatingRingProjections t (d * s.card) (∏ i ∈ s, f i) := by
  rw [SeparatingRingProjections, pow_mul, show (∏ i ∈ s, f i).natAbs = ∏ i ∈ s, (f i).natAbs from map_prod Int.natAbsHom _ _]
  exact Finset.prod_le_pow_card _ _ _ fun i _ => a i
theorem separating_projections_mul {A B : transform_compatible n ℤ} (c : n ≤ t) (a : ∀ i j, SeparatingRingProjections t d (A i j)) (b : ∀ i j, SeparatingRingProjections t e (B i j)) (i j) : SeparatingRingProjections t (d + e + 1) ((A * B) i j) :=
  separating_sum (by simpa using c) fun k => (a i k).mul (b k j)
theorem separating_projections_det {A : transform_compatible n ℤ} (h : 99 ≤ t) (c : n ≤ t) (a : ∀ i j, SeparatingRingProjections t d (A i j)) : SeparatingRingProjections t ((d + 1) * t) A.det := by
  have := Matrix.det_le (abv := AbsoluteValue.abs) (A := A) (x := (t ^ d : ℕ)) fun i j => by
    rw [AbsoluteValue.abs_apply, Int.abs_eq_natAbs]; exact_mod_cast a i j
  rw [AbsoluteValue.abs_apply, Int.abs_eq_natAbs, Fintype.card_fin, nsmul_eq_mul] at this
  refine (show _ ≤ n.factorial * (t ^ d) ^ n by exact_mod_cast this).trans ?_
  rw [add_mul, one_mul, pow_add, pow_mul, mul_comm]
  exact Nat.mul_le_mul (Nat.pow_le_pow_right (Nat.pow_pos (by omega)) c)
    (n.factorial_le_pow.trans ((Nat.pow_le_pow_left c _).trans (Nat.pow_le_pow_right (by omega) c)))
theorem norm_word_sum_le (h : 99 ≤ R) (a : d ≤ e) : CompatibleLevelOperators R d ≤ CompatibleLevelOperators R e := Nat.pow_le_pow_right (by omega) (Nat.pow_le_pow_right (by omega) a)
theorem term_le_fibre_bound (h : 99 ≤ R) : R ≤ CompatibleLevelOperators R k := by simpa [CompatibleLevelOperators] using norm_word_sum_le h (Nat.zero_le k)
theorem compatible_level_pow_le (h : 99 ≤ R) (a : d ≤ R ^ e) : CompatibleLevelOperators R k ^ d ≤ CompatibleLevelOperators R (k + e) := by
  rw [CompatibleLevelOperators, CompatibleLevelOperators, ← pow_mul, pow_add]; exact Nat.pow_le_pow_right (by omega) (Nat.mul_le_mul_left _ a)
theorem refinement_mul (h : 99 ≤ R) : 99 * CompatibleLevelOperators R k ≤ CompatibleLevelOperators R (k + 1) :=
  (Nat.mul_le_mul_right _ (h.trans (term_le_fibre_bound h))).trans ((sq _).symm.trans_le (compatible_level_pow_le h (by rw [pow_one]; omega)))
theorem SeparatingRingProjections.exists_ring_maps_with_nilpotent_images (a : SeparatingRingProjections R d x) (h : 99 ≤ R) (b : d ≤ R ^ k) : x.natAbs ≤ CompatibleLevelOperators R k := a.le h b
theorem Sc.c {L : IntegralLieBracket n} (s : Sc R L) (i a b) : SeparatingRingProjections R 1 (L.c i a b) := by
  have := s.2 i a b; rw [Int.abs_eq_natAbs] at this; rw [SeparatingRingProjections, pow_one]; exact_mod_cast this
theorem Sc.scaled_mul_mem_filtration {L : IntegralLieBracket n} (s : Sc R L) (i j) : SeparatingRingProjections R 4 (scaled_mul_mem_filtration L ℤ i j) := separating_sum (by simpa using s.1) fun a => separating_projections_mul s.1 (s.c i) (s.c j) a a
theorem Sc.exists_integral_commutator_expansion {L : IntegralLieBracket n} (s : Sc R L) (h : 99 ≤ R) (i j a b) : SeparatingRingProjections R 4 ((L.c i * L.c j - L.c j * L.c i) a b) :=
  (separating_projections_mul s.1 (s.c i) (s.c j) a b).fg_adjoin_and_is_transcendence_basis h (separating_projections_mul s.1 (s.c j) (s.c i) a b)

theorem eq_zero_of_radix_dot_product_eq_zero (B : ℕ) : ∀ (l : ℕ) (v : Fin l → ℤ), (∀ k, (v k).natAbs < B) → v ⬝ᵥ (fun k => (B : ℤ) ^ k.1) = 0 → v = 0
  | 0, _, _, _ => Subsingleton.elim _ _
  | l + 1, v, a, e => by
    have e' : v 0 + B * Fin.tail v ⬝ᵥ (fun k => (B : ℤ) ^ k.1) = 0 := by
      simpa [dotProduct, Fin.sum_univ_succ, Finset.mul_sum, pow_succ', Fin.tail, mul_left_comm] using e
    have z : v 0 = 0 := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs ⟨_, (eq_neg_of_add_eq_zero_left e').trans (mul_neg _ _).symm⟩ (by simpa using a 0)
    rw [z, zero_add] at e'
    have := eq_zero_of_radix_dot_product_eq_zero B l _ (fun k => a k.succ) ((mul_eq_zero.1 e').resolve_left (by have := a 0; omega))
    exact funext (Fin.cases z (congrFun this))
theorem adjoint_mul_vec_eq_zero (h : 99 ≤ t) (c : l ≤ t) (d : ℕ) : ∃ μ : Fin l → ℤ, ∀ v, (∀ k, SeparatingRingProjections t d (v k)) → (v ⬝ᵥ μ = 0 → v = 0) ∧ SeparatingRingProjections t (d + (d + 1) * t + 1) (v ⬝ᵥ μ) :=
  ⟨_, fun v a => ⟨eq_zero_of_radix_dot_product_eq_zero (t ^ (d + 1)) l v fun k => (a k).trans_lt (Nat.pow_lt_pow_right (by omega) (by omega)), separating_sum (by simpa using c) fun k =>
    (a k).mul (by rw [SeparatingRingProjections, Int.natAbs_pow, Int.natAbs_natCast, pow_mul]; exact Nat.pow_le_pow_right (Nat.pow_pos (by omega)) (by omega))⟩⟩

end PolynomialMethods.growth_subalgebra
