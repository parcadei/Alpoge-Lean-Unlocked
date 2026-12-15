import P.SubmodulePreorder_M78562

open Filter
open scoped NNReal BigOperators
noncomputable section
namespace w_arith.AllDegreesForm_1
open Ari_102 Ari_102.number_field_zeta_condition MetricCone Ari_102.Pri_101
open Ari_102.PrimeLocalAnalysis (padic_matrix_set_transform weighted_polynomial_submodule_of_lattice_pairs fib_100 lie_preservation_equations prime_measure_space_2 CommonMeasureFamily Core)

namespace ResidueLinearMap
variable {p : ℕ} [Fact p.Prime] {W : prime_measure_space_2 p} {n : ℕ}

theorem uniformization_linear_combination {A : Type} [Fintype A] [DecidableEq A] {Z : A → characteristic_locus → ZMod (p ^ n)}
    (int_109 : siegel_uniformization_1 fun ω α => Z α ω) (L : A → ℤ) {a : A} (ha : L a = 1) :
    siegel_uniformization_1 fun ω (_ : Unit) => ∑ β, (L β : ZMod (p ^ n)) * Z β ω := by
  let f : (A → ZMod (p ^ n)) →+ (Unit → ZMod (p ^ n)) :=
    { toFun := fun z _ => ∑ β, (L β : ZMod (p ^ n)) * z β
      map_zero' := by funext; simp
      map_add' := fun x y => by funext; simp [mul_add, Finset.sum_add_distrib] }
  have hf : Function.Surjective f := fun y => ⟨Pi.single a (y ()), by
    funext u
    simp only [f, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
    rw [Finset.sum_eq_single a (fun b _ hb => by simp [hb]) (by simp)]
    simp [ha]⟩
  exact int_109.comp (PrimeLocalAnalysis.prime_condition_of_surjective f hf)

theorem lifted_field_basis_one : IntegralDifferentialBasis (1 : Matrix Unit Unit (witt_vector_ring p)) := by
  refine linearIndependent_unique_iff.2 fun h => ?_
  have := congrFun h ()
  simp at this

theorem lifted_basis_of_single_row {A : Type} [DecidableEq A] {a b : A} (hab : a ≠ b) (r : A → witt_vector_ring p) (hr : r a = 1) :
    IntegralDifferentialBasis (Matrix.of ![r, Pi.single b 1]) := by
  have e : (fun α l => ((Matrix.of ![r, Pi.single b 1] : Matrix (Fin 2) A (witt_vector_ring p)) α l).coeff 0) =
      ![fun l => (r l).coeff 0, fun l => ((Pi.single b 1 : A → witt_vector_ring p) l).coeff 0] := by
    funext α l
    fin_cases α <;> rfl
  unfold IntegralDifferentialBasis
  rw [e, LinearIndependent.pair_iff]
  intro s t h
  have ha := congrFun h a
  have hs : s = 0 := by simpa [hr, Pi.single_apply, hab] using ha
  subst hs
  have hb := congrFun h b
  simpa using hb

section Rule
variable [NeZero p] {ζ : IndependentSum W n} {ξ : local_measure_index W n} {κ : ℝ}

theorem unit_label_weight_identity (F : SumPullbackCompatibility ζ ξ κ) {A : Type} [Fintype A] [DecidableEq A] {Z : A → characteristic_locus → ZMod (p ^ n)}
    (int_109 : siegel_uniformization_1 fun ω α => Z α ω) (L : A → ℤ) {a : A} (ha : L a = 1) (d : Unit × Fin n → ℝ≥0) :
    ξ Z (Matrix.of fun _ β => (L β : witt_vector_ring p)) d = ζ (fun _ : Unit => fun ω => ∑ β, (L β : ZMod (p ^ n)) * Z β ω) d := by
  have h := F.pull Z (Matrix.of fun _ β => L β) 1 d int_109 (uniformization_linear_combination int_109 L ha) lifted_field_basis_one
  simp only [Matrix.of_apply, Matrix.one_mul] at h
  rw [F.base _ d (uniformization_linear_combination int_109 L ha)] at h
  rw [h]
  rfl

theorem lifted_basis_coordinate (F : SumPullbackCompatibility ζ ξ κ) {A : Type} [Fintype A] [DecidableEq A] {Z : A → characteristic_locus → ZMod (p ^ n)}
    (int_109 : siegel_uniformization_1 fun ω α => Z α ω) (r s : A → witt_vector_ring p) (hw : IntegralDifferentialBasis (Matrix.of ![r, s])) (j : Fin n) :
    ξ Z (Matrix.of ![r, s]) (Pi.single (0, j) 1) = ξ Z (Matrix.of fun _ : Unit => r) (Pi.single ((), j) 1) := by
  let i : Unit ↪ Fin 2 := ⟨fun _ => 0, fun _ _ _ => rfl⟩
  have hz : ∀ q : Fin 2 × Fin n, q.1 ∉ Set.range i → (Pi.single (0, j) 1 : Fin 2 × Fin n → ℝ≥0) q = 0 :=
    fun q hq => Pi.single_eq_of_ne (fun e => hq ⟨(), by rw [e]; rfl⟩) _
  rw [F.sub Z _ i _ int_109 hw hz]
  congr 1
  funext q
  rcases q with ⟨⟨⟩, k⟩
  by_cases e : k = j
  · subst e
    simp only [i, Pi.single_eq_same]
    exact Pi.single_eq_same (M := fun _ : Fin 2 × Fin n => ℝ≥0) ((0 : Fin 2), k) 1
  · simp [e, i]

theorem witt_matrix_transform_compatibility (F : SumPullbackCompatibility ζ ξ κ) {A : Type} [Fintype A] [DecidableEq A] {Z : A → characteristic_locus → ZMod (p ^ n)}
    (int_109 : siegel_uniformization_1 fun ω α => Z α ω) {a b : A} (hab : a ≠ b) {c : ℕ} {t : padic_matrix_set_transform p} (w : Matrix Unit A (witt_vector_ring p))
    (ha : w () a = 1) (hb : w () b = (p : witt_vector_ring p) ^ c * WittVector.teichmuller p t)
    (h0 : ∀ k, k ≠ a → k ≠ b → w () k = 0) (j : Fin n) (hj : (j : ℕ) < c) :
    ξ Z w (Pi.single ((), j) 1) = ζ (fun _ : Unit => Z a) (Pi.single ((), j) 1) := by
  have fr := lifted_basis_of_single_row hab (w ()) ha
  have fr' := lifted_basis_of_single_row (p := p) hab (Pi.single a 1) (by simp)
  have hw : w = Matrix.of fun _ : Unit => w () := by
    ext u l
    rfl
  have h_loc_9611 : ∀ k, norm_kronecker_eq_mul (fun j' => (Pi.single (0, j) 1 : Fin 2 × Fin n → ℝ≥0) (0, j')) (k + c) ≤
      norm_kronecker_eq_mul (fun j' => (Pi.single (0, j) 1 : Fin 2 × Fin n → ℝ≥0) (1, j')) k := by
    intro k
    unfold norm_kronecker_eq_mul
    rw [Finset.sum_eq_zero fun j' _ => ?_]
    · exact bot_le
    · by_cases e : j' = j
      · subst e
        exact ite_eq_right_iff.2 fun h => absurd h (by omega)
      · simp [e]
  have sh := F.finite_polynomial_system_estimate Z (Matrix.of ![w (), Pi.single b 1]) _ 0 1 c (-WittVector.teichmuller p t) (by decide) int_109 fr h_loc_9611
  have row : (Matrix.of ![w (), Pi.single b 1]).updateRow 0
      ((Matrix.of ![w (), Pi.single b 1]) 0 + ((p : witt_vector_ring p) ^ c * -WittVector.teichmuller p t) •
        (Matrix.of ![w (), Pi.single b 1]) 1) = Matrix.of ![Pi.single a 1, Pi.single b 1] := by
    ext α l
    fin_cases α
    · simp only [Matrix.updateRow_self, Fin.zero_eta, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
        Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      by_cases la : l = a
      · subst la
        simp [ha, hab]
      by_cases lb : l = b
      · subst lb
        simp [hb, la]
      · simp [h0 l la lb, la, lb]
    · simp
  rw [row] at sh
  rw [hw, ← lifted_basis_coordinate F int_109 _ _ fr, ← sh, lifted_basis_coordinate F int_109 _ _ fr']
  have e : (Matrix.of fun _ : Unit => (Pi.single a 1 : A → witt_vector_ring p)) =
      Matrix.of fun _ β => (((Pi.single a (1 : ℤ) : A → ℤ) β : ℤ) : witt_vector_ring p) := by
    ext u l
    by_cases la : l = a
    · subst la
      simp
    · simp [la]
  rw [e, unit_label_weight_identity F int_109 _ (a := a) (by simp)]
  congr 2
  funext u ω
  rw [Finset.sum_eq_single a (fun k _ hk => by simp [hk]) (by simp)]
  simp

theorem witt_matrix_unit_compatibility (F : SumPullbackCompatibility ζ ξ κ) {A : Type} [Fintype A] [DecidableEq A] {Z : A → characteristic_locus → ZMod (p ^ n)}
    (int_109 : siegel_uniformization_1 fun ω α => Z α ω) {a b : A} (hab : a ≠ b) {c : ℕ} (u : (padic_matrix_set_transform p)ˣ) (w : Matrix Unit A (witt_vector_ring p))
    (ha : w () a = 1) (hb : w () b = (p : witt_vector_ring p) ^ c * WittVector.teichmuller p (u : padic_matrix_set_transform p))
    (h0 : ∀ k, k ≠ a → k ≠ b → w () k = 0) {N : Sig_100 W.M} (hN : level_set_compatibility ζ ξ Z b N) (d : Unit × Fin n → ℝ≥0) :
    filtration_converges_at_prime p (fun D => unit_action_hom (N.tor p D (transform_padic_unit D u)) •
        ζ (fun _ : Unit => fun ω => ∑ β, ((Pi.single a 1 + p ^ c • Pi.single b 1 : A → ℤ) β : ZMod (p ^ n)) * Z β ω) d)
      (ξ Z w d) := by
  set L : A → ℤ := Pi.single a 1 + p ^ c • Pi.single b 1
  have hL : L a = 1 := by simp [L, hab]
  have fr : IntegralDifferentialBasis (Matrix.of fun (_ : Unit) β => (L β : witt_vector_ring p)) := by
    refine linearIndependent_unique_iff.2 fun h => ?_
    have := congrFun h a
    simp [hL] at this
  have sc : scale_witt_column b u (Matrix.of fun (_ : Unit) β => (L β : witt_vector_ring p)) = w := by
    ext v l
    rcases v with ⟨⟩
    by_cases lb : l = b
    · subst lb
      simp [scale_witt_column, L, hb, Pi.single_apply, hab.symm, mul_comm]
    by_cases la : l = a
    · subst la
      simp [scale_witt_column, L, ha, lb]
    · simp [scale_witt_column, L, h0 l la lb, la, lb]
  have h := hN.2 (Matrix.of fun (_ : Unit) β => (L β : witt_vector_ring p)) d u fr
  rw [sc] at h
  rw [← unit_label_weight_identity F int_109 L hL d]
  exact h

end Rule

theorem eq_of_square_corner_bounds_1 (lim : prime_measure_square_corner_bounds) {M : Fin_101.{0} (padic_matrix_set_transform p)} {x x' : ℕ → M.F} {y y' : M.F}
    (hx : filtration_converges_at_prime p x y) (hx' : filtration_converges_at_prime p x' y')
    (mab_100 : ∃ C : ℝ, ∀ᶠ D in atTop, SquareCornerBounds (x D) (x' D) (C / (p : ℝ) ^ D)) : y = y' := by
  obtain ⟨C, hC⟩ := mab_100
  obtain ⟨c', hc'⟩ := hx'
  have hy' : filtration_converges_at_prime p x y' := ⟨C + c', (hC.and hc').mono fun D h => by
    rw [add_div]
    exact h.1.trans h.2⟩
  exact (lim p M x).2.1 y y' hx hy'

theorem uniform_single_coordinate {A : Type} [Fintype A] [DecidableEq A] {Z : A → characteristic_locus → ZMod (p ^ n)} (int_109 : siegel_uniformization_1 fun ω α => Z α ω)
    (a : A) : siegel_uniformization_1 fun ω (_ : Unit) => Z a ω := by
  have h := uniformization_linear_combination int_109 (Pi.single a 1) (a := a) (by simp)
  convert h using 3 with ω u
  rw [Finset.sum_eq_single a (fun k _ hk => by simp [hk]) (by simp)]
  simp

section Dense
variable [NeZero p] {D : CommonMeasureFamily W} (S : DerivationEmbeddingInvariance D) (U : Set ℝ) [W.IsDense]

theorem rare_residue_error_bound (hγ : InseparableResidueComparison p (recursive_weight_bound U)) {m o : ℕ} (ho : o < m + 1) {L : characteristic_locus → ZMod (p ^ (m + 1))}
    (hL : siegel_uniformization_1 fun ω (_ : Unit) => L ω) :
    S.exists_simultaneous_valuation_witness (recursive_weight_bound U) (o + 1) (fun _ : Unit => fun ω => PrimeLocalAnalysis.dist_le_of_rare_residue_error p (o + 1) (L ω)) (Pi.single ((), Fin.last o) 1) =
      S.exists_simultaneous_valuation_witness (recursive_weight_bound U) (m + 1) (fun _ : Unit => L) (Pi.single ((), ⟨o, ho⟩) 1) := by
  have hL' : siegel_uniformization_1 fun ω (_ : Unit) => PrimeLocalAnalysis.dist_le_of_rare_residue_error p (o + 1) (L ω) :=
    uniformization_reduce_pow hL (k := fun _ => o + 1) fun _ => by omega
  rw [S.eval_single_eq_coordinate hγ hL', S.eval_single_eq_coordinate hγ hL, Fin.val_last]
  rw [← S.filtration_up_trans (n := m + 1) (j := o + 1) (j' := o + 1) le_rfl (by omega)]
  rfl

end Dense
end ResidueLinearMap

end w_arith.AllDegreesForm_1
