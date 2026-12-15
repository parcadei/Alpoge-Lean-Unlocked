import P.HeightAxioms_M95060
import P.ExistsRingMapsWithNilpotentImages_M58304

set_option autoImplicit false
namespace PolynomialMethods.B
open PolynomialMatrix_4 (ContainsSpecialLinear_1 E Le)
variable {B B' j k R : ℕ} {p q : ℚ}

theorem exists_bounded_fraction_1 : HeightAxioms B q ↔ ∃ (a : ℤ) (d : ℕ), a.natAbs ≤ B ∧ 0 < d ∧ d ≤ B ∧ q = a / d := by
  refine ⟨fun h => ⟨_, _, h.1, q.den_pos, h.2, q.num_div_den.symm⟩, ?_⟩
  rintro ⟨a, d, h1, d0, h2, rfl⟩
  rw [← Int.cast_natCast, ← Rat.divInt_eq_div]
  refine ⟨?_, (Nat.le_of_dvd d0 (Int.natCast_dvd_natCast.1 (Rat.den_dvd a d))).trans h2⟩
  obtain rfl | a0 := eq_or_ne a 0
  · simp
  · exact (Nat.le_of_dvd (Int.natAbs_pos.2 a0) (Int.natAbs_dvd_natAbs.2 (Rat.num_dvd a (by exact_mod_cast d0.ne')))).trans h1
theorem log_height_monomials_le_1 (h : HeightAxioms B q) (l : B ≤ B') : HeightAxioms B' q := ⟨h.1.trans l, h.2.trans l⟩
theorem height_le_of_embedding_bounds {a : ℤ} (h : |a| ≤ B) (l : 0 < B) : HeightAxioms B a := ⟨by rw [Int.abs_eq_natAbs] at h; exact_mod_cast h, l⟩
theorem height_discrepancy_bounded (h : HeightAxioms B q) : |q| ≤ B := by
  rw [← q.num_div_den, abs_div, Nat.abs_cast, ← Int.cast_abs, ← Nat.cast_natAbs]
  exact (div_le_self (Nat.cast_nonneg _) (by exact_mod_cast q.den_pos)).trans (Nat.cast_le.2 h.1)
theorem height_axioms_mul (h : HeightAxioms B p) (h' : HeightAxioms B' q) : HeightAxioms (B * B') (p * q) := by
  obtain ⟨a, d, a1, d0, d1, rfl⟩ := exists_bounded_fraction_1.1 h
  obtain ⟨b, e, evr_100, e0, e1, rfl⟩ := exists_bounded_fraction_1.1 h'
  exact exists_bounded_fraction_1.2 ⟨a * b, d * e, (Int.natAbs_mul a b).trans_le (Nat.mul_le_mul a1 evr_100), by positivity, Nat.mul_le_mul d1 e1, by
    push_cast; rw [div_mul_div_comm]⟩
theorem height_axioms_add (h : HeightAxioms B p) (h' : HeightAxioms B' q) : HeightAxioms (B * B' + B * B') (p + q) := by
  obtain ⟨a, d, a1, d0, d1, rfl⟩ := exists_bounded_fraction_1.1 h
  obtain ⟨b, e, evr_100, e0, e1, rfl⟩ := exists_bounded_fraction_1.1 h'
  refine exists_bounded_fraction_1.2 ⟨a * e + d * b, d * e, (Int.natAbs_add_le _ _).trans ?_, by positivity,
    (Nat.mul_le_mul d1 e1).trans (Nat.le_add_right _ _), by push_cast; field_simp⟩
  rw [Int.natAbs_mul, Int.natAbs_mul]
  exact Nat.add_le_add (Nat.mul_le_mul a1 e1) (Nat.mul_le_mul d1 evr_100)
theorem height_sum_elim {ι : Type} {f : ι → ℚ} (s : Finset ι) (h : ∀ i, HeightAxioms B (f i)) : HeightAxioms ((B + B) ^ s.card) (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨by simp, by simp⟩
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.card_insert_of_notMem ha, pow_succ', add_mul]
    exact height_axioms_add (h a) ih
def residue_subgroup (j R : ℕ) (q : ℚ) : Prop := ∃ B, HeightAxioms B q ∧ Le j R B
def rational_matrix_bound {a b : Type} (j R : ℕ) (A : Matrix a b ℚ) : Prop := ∀ x y, residue_subgroup j R (A x y)
namespace residue_subgroup
theorem measure_singleton_eq_zero (h : HeightAxioms B q) (l : B ≤ R) : residue_subgroup j R q := ⟨B, h, .measure_singleton_eq_zero l⟩
theorem mono (h : residue_subgroup j R q) (l : j ≤ k := by omega) : residue_subgroup k R q := h.imp fun _ a => ⟨a.1, a.2.mono l⟩
theorem differential_elimination_bound (b : ContainsSpecialLinear_1 R) (h : residue_subgroup j R q) : HeightAxioms (PolynomialMatrix_4.exists_ring_maps_with_nilpotent_images j R) q := h.elim fun _ a => log_height_monomials_le_1 a.1 (a.2 b)
theorem con_101 (b : ContainsSpecialLinear_1 R) (h : residue_subgroup j (E k R) q) (l : j ≤ 99 := by omega) : HeightAxioms (E (k + 1) R) q :=
  h.elim fun _ a => log_height_monomials_le_1 a.1 (PolynomialMatrix_4.con_101 b (a.2.mono l))
theorem mul (h : residue_subgroup j R p) (h' : residue_subgroup j R q) : residue_subgroup (j + 1) R (p * q) :=
  let ⟨_, a, b⟩ := h; let ⟨_, a', b'⟩ := h'; ⟨_, height_axioms_mul a a', b.mul b'⟩
theorem add (h : residue_subgroup j R p) (h' : residue_subgroup j R q) : residue_subgroup (j + 2) R (p + q) :=
  let ⟨_, a, b⟩ := h; let ⟨_, a', b'⟩ := h'; ⟨_, height_axioms_add a a', (b.mul b').add (b.mul b')⟩
theorem exi_106 (h : residue_subgroup j R q) : residue_subgroup j R (-q) := h.imp fun _ a => ⟨⟨by simpa using a.1.1, a.1.2⟩, a.2⟩
theorem fg_adjoin_and_is_transcendence_basis (h : residue_subgroup j R p) (h' : residue_subgroup j R q) : residue_subgroup (j + 2) R (p - q) := sub_eq_add_neg p q ▸ h.add h'.exi_106
theorem computable_ite (c : Prop) [Decidable c] (h : residue_subgroup j R p) : residue_subgroup j R (if c then p else 0) := by
  split_ifs
  exacts [h, ⟨1, ⟨by simp, by simp⟩, .exists_exponential_counting_parameters⟩]
theorem tendsto_of_flat_valuation_transfer : residue_subgroup j R 1 := ⟨1, ⟨by simp, by simp⟩, .exists_exponential_counting_parameters⟩
theorem pol_100 {ι : Type} [Fintype ι] {f : ι → ℚ} (b : ContainsSpecialLinear_1 R) (c : Le j R (Fintype.card ι)) (h : ∀ i, residue_subgroup j R (f i)) :
    residue_subgroup (j + 3) R (∑ i, f i) := ⟨_, height_sum_elim _ fun i => (h i).differential_elimination_bound b, (Le.add (fun _ => le_rfl) fun _ => le_rfl).pow (c.mono (by omega))⟩
end residue_subgroup
namespace rational_matrix_bound
variable {a b c : Type} {A A' : Matrix a b ℚ}
theorem mono (h : rational_matrix_bound j R A) (l : j ≤ k := by omega) : rational_matrix_bound k R A := fun x y => (h x y).mono l
theorem add (h : rational_matrix_bound j R A) (h' : rational_matrix_bound j R A') : rational_matrix_bound (j + 2) R (A + A') := fun x y => (h x y).add (h' x y)
theorem fg_adjoin_and_is_transcendence_basis (h : rational_matrix_bound j R A) (h' : rational_matrix_bound j R A') : rational_matrix_bound (j + 2) R (A - A') := fun x y => (h x y).fg_adjoin_and_is_transcendence_basis (h' x y)
theorem smul (h : residue_subgroup j R q) (h' : rational_matrix_bound j R A) : rational_matrix_bound (j + 1) R (q • A) := fun x y => h.mul (h' x y)
theorem tendsto_of_flat_valuation_transfer [DecidableEq a] : rational_matrix_bound j R (1 : Matrix a a ℚ) := fun _ _ => residue_subgroup.computable_ite _ residue_subgroup.tendsto_of_flat_valuation_transfer
theorem mul [Fintype b] {C : Matrix b c ℚ} (g : ContainsSpecialLinear_1 R) (l : Fintype.card b ≤ R) (h : rational_matrix_bound j R A) (h' : rational_matrix_bound j R C) :
    rational_matrix_bound (j + 4) R (A * C) := fun x y => residue_subgroup.pol_100 g (.measure_singleton_eq_zero l) fun i => (h x i).mul (h' i y)
theorem pol_100 {ι : Type} [Fintype ι] {f : ι → Matrix a b ℚ} (g : ContainsSpecialLinear_1 R) (l : Fintype.card ι ≤ R) (h : ∀ i, rational_matrix_bound j R (f i)) :
    rational_matrix_bound (j + 3) R (∑ i, f i) := fun x y => by rw [Matrix.sum_apply]; exact residue_subgroup.pol_100 g (.measure_singleton_eq_zero l) fun i => h i x y
end rational_matrix_bound

end PolynomialMethods.B
