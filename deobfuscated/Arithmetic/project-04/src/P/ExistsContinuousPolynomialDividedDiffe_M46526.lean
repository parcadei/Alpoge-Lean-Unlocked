import Mathlib
import P.IteratedPartialDerivativeEqIterateTail_M59773
import P.HalfCharacteristicMemLevel_M09811
import P.AevalAlongAffineLine_M52925
import P.WeierstrassMarkedValueRelation_M70814

set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace residue_matrix_condition_6.WeierstrassPolynomials_1.WeierstrassEquation_1

open residue_matrix_condition_6.WeierstrassPolynomials_1 residue_matrix_condition_6.WeierstrassPolynomials_1.Z

noncomputable section

section Gen

variable {B B' : Type} [CommRing B] [Algebra ℂ B] [CommRing B'] [Algebra ℂ B']

theorem iterated_derivation_map_1 {n : ℕ} (δ : Fin n → Derivation ℂ B B) (δ' : Fin n → Derivation ℂ B' B')
    (φ : B' → B) (h : ∀ j b, φ (δ' j b) = δ j (φ b)) (μ : Fin n →₀ ℕ) (b : B') :
    iterated_partial_derivative_1 δ μ (φ b) = φ (iterated_partial_derivative_1 δ' μ b) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [MatrixSubspaces_2.iterated_partial_derivative_eq_iterate_tail, MatrixSubspaces_2.iterated_partial_derivative_eq_iterate_tail,
      ih (fun j => δ j.succ) (fun j => δ' j.succ) (fun j b => h j.succ b)]
    have hc : Function.Semiconj φ (δ' 0) (δ 0) := fun b => h 0 b
    exact ((hc.iterate_right (μ 0)) _).symm

theorem iterated_derivation_add_single_2 {n : ℕ} (δ : Fin n → Derivation ℂ B B)
    (hc : ∀ i j b, δ i (δ j b) = δ j (δ i b)) (μ : Fin n →₀ ℕ) (j : Fin n) (b : B) :
    iterated_partial_derivative_1 δ (μ + Finsupp.single j 1) b = iterated_partial_derivative_1 δ μ (δ j b) := by
  induction n with
  | zero => exact j.elim0
  | succ n ih =>
    rw [MatrixSubspaces_2.iterated_partial_derivative_eq_iterate_tail, MatrixSubspaces_2.iterated_partial_derivative_eq_iterate_tail]
    refine Fin.cases ?_ (fun j => ?_) j
    · have h1 : (μ + Finsupp.single 0 1).tail = μ.tail := by
        ext k
        simp [Finsupp.tail_apply, Finsupp.single_apply, (Fin.succ_ne_zero k).symm]
      have h2 : (μ + Finsupp.single (0 : Fin (n + 1)) 1 : Fin (n + 1) →₀ ℕ) 0 = μ 0 + 1 := by simp
      rw [h1, h2, Function.iterate_succ_apply,
        iterated_derivation_map_1 (fun j => δ j.succ) (fun j => δ j.succ) (δ 0) (fun k b => hc 0 k.succ b)]
    · have h1 : (μ + Finsupp.single j.succ 1).tail = μ.tail + Finsupp.single j 1 := by
        ext k
        simp [Finsupp.tail_apply, Finsupp.single_apply, Fin.succ_inj]
      have h2 : (μ + Finsupp.single j.succ 1 : Fin (n + 1) →₀ ℕ) 0 = μ 0 := by
        simp [Finsupp.single_apply, (Fin.succ_ne_zero j).symm]
      rw [h1, h2, ih (fun j => δ j.succ) (fun a b c => hc a.succ b.succ c)]

theorem factorial_product_succ {n : ℕ} (μ : Fin n →₀ ℕ) (j : Fin n) :
    (∏ k, (((μ + Finsupp.single j 1 : Fin n →₀ ℕ) k).factorial : ℂ)) =
      ((μ j : ℂ) + 1) * ∏ k, ((μ k).factorial : ℂ) := by
  classical
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ j),
    ← Finset.mul_prod_erase Finset.univ (fun k => ((μ k).factorial : ℂ)) (Finset.mem_univ j)]
  have h_mem_588 : ∏ k ∈ Finset.univ.erase j, (((μ + Finsupp.single j 1 : Fin n →₀ ℕ) k).factorial : ℂ) =
      ∏ k ∈ Finset.univ.erase j, ((μ k).factorial : ℂ) := by
    refine Finset.prod_congr rfl fun k hk => ?_
    have hk' : k ≠ j := Finset.ne_of_mem_erase hk
    simp [Finsupp.single_apply, hk'.symm]
  rw [h_mem_588]
  simp [Nat.factorial_succ]
  ring

theorem pderiv_derivation_taylor_series {n : ℕ} (δ : Fin n → Derivation ℂ B B)
    (hc : ∀ i j b, δ i (δ j b) = δ j (δ i b)) (α : B →+* ℂ) (j : Fin n) (b : B) :
    MvPowerSeries.pderiv j (derivation_taylor_series_2 δ α b) = derivation_taylor_series_2 δ α (δ j b) := by
  ext μ
  rw [MvPowerSeries.coeff_pderiv]
  show derivation_taylor_series_2 δ α b (μ + Finsupp.single j 1 : Fin n →₀ ℕ) * ((μ j : ℂ) + 1) = derivation_taylor_series_2 δ α (δ j b) μ
  unfold derivation_taylor_series_2
  rw [iterated_derivation_add_single_2 δ hc, factorial_product_succ]
  have h1 : ((μ j : ℂ) + 1) ≠ 0 := Nat.cast_add_one_ne_zero _
  have h2 : (∏ k, ((μ k).factorial : ℂ)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun k _ => Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  field_simp

theorem iterate_semiconj_apply {X Y : Type} (f : X → Y) (g : X → X) (g' : Y → Y)
    (h : ∀ x, g' (f x) = f (g x)) (k : ℕ) (x : X) : g'^[k] (f x) = f (g^[k] x) := by
  have hc : Function.Semiconj f g g' := fun x => (h x).symm
  exact ((hc.iterate_right k) x).symm

theorem constant_coeff_derivation_taylor_series {n : ℕ} (δ : Fin n → Derivation ℂ B B) (α : B →+* ℂ) (b : B) :
    MvPowerSeries.constantCoeff (derivation_taylor_series_2 δ α b) = α b := by
  rw [← MvPowerSeries.coeff_zero_eq_constantCoeff_apply]
  show derivation_taylor_series_2 δ α b 0 = α b
  unfold derivation_taylor_series_2 iterated_partial_derivative_1
  simp

theorem iterated_derivation_of_ne_zero {n : ℕ} (δ : Fin n → Derivation ℂ B B) (g : B) (h : ∀ j, δ j g = 0)
    (μ : Fin n →₀ ℕ) : iterated_partial_derivative_1 δ μ g = g ∨ iterated_partial_derivative_1 δ μ g = 0 := by
  induction n with
  | zero => left; rfl
  | succ n ih =>
    rw [MatrixSubspaces_2.iterated_partial_derivative_eq_iterate_tail]
    have hz : ∀ k, (⇑(δ 0))^[k] (0 : B) = 0 := fun k => Function.iterate_fixed (map_zero _) k
    rcases ih (fun j => δ j.succ) (fun j => h j.succ) μ.tail with e | e <;> rw [e]
    · rcases Nat.eq_zero_or_pos (μ 0) with h0 | h0
      · left; rw [h0]; rfl
      · right
        obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero h0.ne'
        rw [hk, Function.iterate_succ_apply, h 0, hz]
    · right; exact hz _

theorem derivation_taylor_series_eq_zero {n : ℕ} (δ : Fin n → Derivation ℂ B B) (α : B →+* ℂ) (g : B)
    (h : ∀ j, δ j g = 0) (hα : α g = 0) : derivation_taylor_series_2 δ α g = 0 := by
  ext μ
  show derivation_taylor_series_2 δ α g μ = 0
  unfold derivation_taylor_series_2
  rcases iterated_derivation_of_ne_zero δ g h μ with e | e <;> rw [e] <;> simp [hα]

theorem taylor_series_of_partial_equations {n : ℕ} {X : Type} (δ : Fin n → X → X) (h_mem_619 h_cont_96 : X → MvPowerSeries (Fin n) ℂ)
    (h1 : ∀ j b, MvPowerSeries.pderiv j (h_mem_619 b) = h_mem_619 (δ j b))
    (h2 : ∀ j b, MvPowerSeries.pderiv j (h_cont_96 b) = h_cont_96 (δ j b))
    (h0 : ∀ b, MvPowerSeries.constantCoeff (h_mem_619 b) = MvPowerSeries.constantCoeff (h_cont_96 b))
    (b : X) : h_mem_619 b = h_cont_96 b := by
  ext μ
  revert b
  refine Finsupp.induction μ ?_ ?_
  · intro b
    rw [MvPowerSeries.coeff_zero_eq_constantCoeff_apply, MvPowerSeries.coeff_zero_eq_constantCoeff_apply, h0]
  · intro a k f _ _ ih
    have key : ∀ t : ℕ, ∀ b, MvPowerSeries.coeff (Finsupp.single a t + f) (h_mem_619 b) =
        MvPowerSeries.coeff (Finsupp.single a t + f) (h_cont_96 b) := by
      intro t
      induction t with
      | zero => simpa using ih
      | succ t h_loc_8612 =>
        intro b
        have e1 := congrArg (MvPowerSeries.coeff (Finsupp.single a t + f)) (h1 a b)
        have e2 := congrArg (MvPowerSeries.coeff (Finsupp.single a t + f)) (h2 a b)
        rw [MvPowerSeries.coeff_pderiv] at e1 e2
        have hs : Finsupp.single a t + f + Finsupp.single a 1 = Finsupp.single a (t + 1) + f := by
          rw [Finsupp.single_add]; abel
        rw [hs] at e1 e2
        have eva_108 : (((Finsupp.single a t + f : Fin n →₀ ℕ) a : ℕ) : ℂ) + 1 ≠ 0 :=
          Nat.cast_add_one_ne_zero _
        have := e1.trans ((h_loc_8612 (δ a b)).trans e2.symm)
        exact mul_right_cancel₀ eva_108 this
    exact key k

end Gen

section Res

variable {k : ℕ}

def restrict_power_series (f : MvPowerSeries (Fin (k + 1)) ℂ) : MvPowerSeries (Fin k) ℂ :=
  fun μ => MvPowerSeries.coeff (Finsupp.cons 0 μ) f

def reduction_eq_one_iff (k : ℕ) : MvPowerSeries (Fin (k + 1)) ℂ →+* MvPowerSeries (Fin k) ℂ where
  toFun f := restrict_power_series f
  map_one' := by
    ext μ
    show MvPowerSeries.coeff (Finsupp.cons 0 μ) 1 = MvPowerSeries.coeff μ 1
    rw [MvPowerSeries.coeff_one, MvPowerSeries.coeff_one]
    have : (Finsupp.cons 0 μ = 0) ↔ μ = 0 := by
      constructor
      · intro h
        ext i
        have := congrArg (fun s => s i.succ) h
        simpa [Finsupp.cons_succ] using this
      · intro h; rw [h, Finsupp.cons_zero_zero]
    simp only [this]
  map_mul' := by
    intro f g
    ext μ
    show MvPowerSeries.coeff (Finsupp.cons 0 μ) (f * g) = _
    rw [MvPowerSeries.coeff_mul, MvPowerSeries.coeff_mul]
    symm
    refine Finset.sum_nbij' (fun p => (Finsupp.cons 0 p.1, Finsupp.cons 0 p.2))
      (fun q => (q.1.tail, q.2.tail)) ?_ ?_ ?_ ?_ ?_
    · intro p hp
      have hp' : p.1 + p.2 = μ := Finset.HasAntidiagonal.mem_antidiagonal.1 hp
      rw [Finset.HasAntidiagonal.mem_antidiagonal, MatrixSubspaces_2.finsupp_cons_add_cons, hp']
    · intro q hq
      have hq' : q.1 + q.2 = Finsupp.cons 0 μ := Finset.HasAntidiagonal.mem_antidiagonal.1 hq
      rw [Finset.HasAntidiagonal.mem_antidiagonal, ← MatrixSubspaces_2.finsupp_tail_add, hq',
        Finsupp.tail_cons]
    · intro p _
      simp [Finsupp.tail_cons]
    · intro q hq
      have hq' : q.1 + q.2 = Finsupp.cons 0 μ := Finset.HasAntidiagonal.mem_antidiagonal.1 hq
      have h0 : q.1 0 + q.2 0 = 0 := by
        have := congrArg (fun s => s 0) hq'
        simpa [Finsupp.cons_zero] using this
      have a0 : q.1 0 = 0 := by omega
      have exi_122 : q.2 0 = 0 := by omega
      ext1
      · show Finsupp.cons 0 q.1.tail = q.1
        rw [← a0, Finsupp.cons_tail]
      · show Finsupp.cons 0 q.2.tail = q.2
        rw [← exi_122, Finsupp.cons_tail]
    · intro p _
      rfl
  map_zero' := by
    ext μ
    rfl
  map_add' := by
    intro f g
    ext μ
    show MvPowerSeries.coeff (Finsupp.cons 0 μ) (f + g) = _
    rw [map_add]
    rfl

theorem coeff_restrict_first_variable_zero (f : MvPowerSeries (Fin (k + 1)) ℂ) (μ : Fin k →₀ ℕ) :
    MvPowerSeries.coeff μ (reduction_eq_one_iff k f) = MvPowerSeries.coeff (Finsupp.cons 0 μ) f := rfl

end Res

end

end residue_matrix_condition_6.WeierstrassPolynomials_1.WeierstrassEquation_1

namespace residue_matrix_condition_6.WeierstrassPolynomials_1.WeierstrassEquation_1

open residue_matrix_condition_6.WeierstrassPolynomials_1 residue_matrix_condition_6.WeierstrassPolynomials_1.Z MvPolynomial

noncomputable section

theorem fin_eight_cases (k : Fin 8) : (∃ i : Fin 4, k = Fin.castAdd 4 i) ∨ ∃ i : Fin 4, k = Fin.natAdd 4 i := by
  revert k; decide

theorem derivations_commute_of_commute_on_vars {σ : Type} (D1 D2 : Derivation ℂ (MvPolynomial σ ℂ) (MvPolynomial σ ℂ))
    (h : ∀ k, D1 (D2 (X k)) = D2 (D1 (X k))) (p : MvPolynomial σ ℂ) : D1 (D2 p) = D2 (D1 p) := by
  have hz : ⁅D1, D2⁆ = 0 := MvPolynomial.derivation_ext fun k => by
    rw [Derivation.commutator_apply, h k, sub_self]; rfl
  have := congrArg (fun D : Derivation ℂ (MvPolynomial σ ℂ) (MvPolynomial σ ℂ) => D p) hz
  simp only [Derivation.commutator_apply] at this
  exact sub_eq_zero.mp this

theorem derivation_two_mul {A : Type} [CommRing A] [Algebra ℂ A] (D : Derivation ℂ A A) (p : A) :
    D (2 * p) = 2 * D p := by
  rw [two_mul, map_add, two_mul]

section NormalizedDerivationPair

variable {l : ℂ} (Λ : PeriodPairCorrespondence l)

def weierstrass_coordinate_derivation_1 (i : Fin 4) : Derivation ℂ polynomial_index_type_2 polynomial_index_type_2 :=
  (2 * directional_valuation i) • MvPolynomial.pderiv (Sum.inl (Fin.castAdd 4 i)) +
    (Polynomial.aeval (coordinate_variable i) (Polynomial.derivative (Λ.trace_mul_nilpotent_eq_zero i))) •
      MvPolynomial.pderiv (Sum.inl (Fin.natAdd 4 i))

def weierstrass_derivation (v : Fin 4 → ℂ) : Derivation ℂ polynomial_index_type_2 polynomial_index_type_2 := ∑ i, v i • weierstrass_coordinate_derivation_1 Λ i

theorem directional_deriv_coordinate (v : Fin 4 → ℂ) (i : Fin 4) : weierstrass_derivation Λ v (coordinate_variable i) = v i • (2 * directional_valuation i) := by
  simp only [weierstrass_derivation, weierstrass_coordinate_derivation_1, Fin.sum_univ_four, Derivation.add_apply, Derivation.smul_apply, coordinate_variable,
    MvPolynomial.pderiv_X]
  fin_cases i <;> simp [Fin.ext_iff, directional_valuation]

theorem directional_deriv_valuation (v : Fin 4 → ℂ) (i : Fin 4) :
    weierstrass_derivation Λ v (directional_valuation i) = v i • Polynomial.aeval (coordinate_variable i) (Polynomial.derivative (Λ.trace_mul_nilpotent_eq_zero i)) := by
  simp only [weierstrass_derivation, weierstrass_coordinate_derivation_1, Fin.sum_univ_four, Derivation.add_apply, Derivation.smul_apply, directional_valuation,
    MvPolynomial.pderiv_X]
  fin_cases i <;> simp [Fin.ext_iff, coordinate_variable]

theorem directional_deriv_torsion_eq_zero (v : Fin 4 → ℂ) (i : Fin 4) : weierstrass_derivation Λ v (torsion_x_mem_valuation_subring i) = 0 := by
  simp only [weierstrass_derivation, weierstrass_coordinate_derivation_1, Fin.sum_univ_four, Derivation.add_apply, Derivation.smul_apply, torsion_x_mem_valuation_subring,
    MvPolynomial.pderiv_X]
  simp

theorem directional_deriv_weight_eq_zero (v : Fin 4 → ℂ) (i : Fin 4) : weierstrass_derivation Λ v (coordinate_local_weight i) = 0 := by
  simp only [weierstrass_derivation, weierstrass_coordinate_derivation_1, Fin.sum_univ_four, Derivation.add_apply, Derivation.smul_apply, coordinate_local_weight,
    MvPolynomial.pderiv_X]
  simp

theorem coordinate_derivative_torsion (v : Fin 4 → ℂ) (i : Fin 4) : directional_derivation Λ v (torsion_x_mem_valuation_subring i) = v i • (2 * coordinate_local_weight i) := by
  simp only [directional_derivation, four_coordinate_derivation, Fin.sum_univ_four, Derivation.add_apply, Derivation.smul_apply, torsion_x_mem_valuation_subring,
    MvPolynomial.pderiv_X]
  fin_cases i <;> simp [Fin.ext_iff, coordinate_local_weight]

theorem coordinate_derivative_local_weight (v : Fin 4 → ℂ) (i : Fin 4) :
    directional_derivation Λ v (coordinate_local_weight i) = v i • Polynomial.aeval (torsion_x_mem_valuation_subring i) (Polynomial.derivative (Λ.trace_mul_nilpotent_eq_zero i)) := by
  simp only [directional_derivation, four_coordinate_derivation, Fin.sum_univ_four, Derivation.add_apply, Derivation.smul_apply, coordinate_local_weight,
    MvPolynomial.pderiv_X]
  fin_cases i <;> simp [Fin.ext_iff, torsion_x_mem_valuation_subring]

theorem vertical_derivation_coordinate_eq_zero (v : Fin 4 → ℂ) (i : Fin 4) : directional_derivation Λ v (coordinate_variable i) = 0 := by
  simp only [directional_derivation, four_coordinate_derivation, Fin.sum_univ_four, Derivation.add_apply, Derivation.smul_apply, coordinate_variable,
    MvPolynomial.pderiv_X]
  simp

theorem vertical_derivation_direction_eq_zero (v : Fin 4 → ℂ) (i : Fin 4) : directional_derivation Λ v (directional_valuation i) = 0 := by
  simp only [directional_derivation, four_coordinate_derivation, Fin.sum_univ_four, Derivation.add_apply, Derivation.smul_apply, directional_valuation,
    MvPolynomial.pderiv_X]
  simp

def lie_filtration_condition (D : Derivation ℂ polynomial_index_type_2 polynomial_index_type_2) (c : Fin 4 ⊕ Fin 4 → ℂ) : Prop :=
  ∀ i, D (coordinate_variable i) = c (Sum.inl i) • (2 * directional_valuation i) ∧
    D (directional_valuation i) = c (Sum.inl i) • Polynomial.aeval (coordinate_variable i) (Polynomial.derivative (Λ.trace_mul_nilpotent_eq_zero i)) ∧
    D (torsion_x_mem_valuation_subring i) = c (Sum.inr i) • (2 * coordinate_local_weight i) ∧
    D (coordinate_local_weight i) = c (Sum.inr i) • Polynomial.aeval (torsion_x_mem_valuation_subring i) (Polynomial.derivative (Λ.trace_mul_nilpotent_eq_zero i))

theorem horizontal_lie_filtration (v : Fin 4 → ℂ) : lie_filtration_condition Λ (weierstrass_derivation Λ v) (Sum.elim v 0) := fun i =>
  ⟨directional_deriv_coordinate Λ v i, directional_deriv_valuation Λ v i, by rw [directional_deriv_torsion_eq_zero]; simp, by rw [directional_deriv_weight_eq_zero]; simp⟩

theorem lie_filtration_directional_derivation (v : Fin 4 → ℂ) : lie_filtration_condition Λ (directional_derivation Λ v) (Sum.elim 0 v) := fun i =>
  ⟨by rw [vertical_derivation_coordinate_eq_zero]; simp, by rw [vertical_derivation_direction_eq_zero]; simp, coordinate_derivative_torsion Λ v i, coordinate_derivative_local_weight Λ v i⟩

theorem lie_derivations_commute {D1 D2 : Derivation ℂ polynomial_index_type_2 polynomial_index_type_2} {c1 c2 : Fin 4 ⊕ Fin 4 → ℂ}
    (h1 : lie_filtration_condition Λ D1 c1) (h2 : lie_filtration_condition Λ D2 c2) (p : polynomial_index_type_2) : D1 (D2 p) = D2 (D1 p) := by
  refine derivations_commute_of_commute_on_vars D1 D2 (fun k => ?_) p
  rcases k with k | k <;> rcases fin_eight_cases k with ⟨i, rfl⟩ | ⟨i, rfl⟩
  · show D1 (D2 (coordinate_variable i)) = D2 (D1 (coordinate_variable i))
    rw [(h2 i).1, (h1 i).1, Derivation.map_smul, Derivation.map_smul, derivation_two_mul, derivation_two_mul, (h1 i).2.1, (h2 i).2.1]
    simp only [MvPolynomial.smul_eq_C_mul]; ring
  · show D1 (D2 (directional_valuation i)) = D2 (D1 (directional_valuation i))
    rw [(h2 i).2.1, (h1 i).2.1, Derivation.map_smul, Derivation.map_smul, Derivation.map_aeval, Derivation.map_aeval,
      (h1 i).1, (h2 i).1]
    simp only [MvPolynomial.smul_eq_C_mul]; ring
  · show D1 (D2 (torsion_x_mem_valuation_subring i)) = D2 (D1 (torsion_x_mem_valuation_subring i))
    rw [(h2 i).2.2.1, (h1 i).2.2.1, Derivation.map_smul, Derivation.map_smul, derivation_two_mul, derivation_two_mul, (h1 i).2.2.2,
      (h2 i).2.2.2]
    simp only [MvPolynomial.smul_eq_C_mul]; ring
  · show D1 (D2 (coordinate_local_weight i)) = D2 (D1 (coordinate_local_weight i))
    rw [(h2 i).2.2.2, (h1 i).2.2.2, Derivation.map_smul, Derivation.map_smul, Derivation.map_aeval, Derivation.map_aeval,
      (h1 i).2.2.1, (h2 i).2.2.1]
    simp only [MvPolynomial.smul_eq_C_mul]; ring

theorem coordinate_curve_relation_derivative {D : Derivation ℂ polynomial_index_type_2 polynomial_index_type_2} {c : Fin 4 ⊕ Fin 4 → ℂ} (h : lie_filtration_condition Λ D c)
    (i : Fin 4) : D (directional_valuation i ^ 2 - Polynomial.aeval (coordinate_variable i) (Λ.trace_mul_nilpotent_eq_zero i)) = 0 := by
  rw [map_sub, Derivation.leibniz_pow, Derivation.map_aeval, (h i).1, (h i).2.1]
  simp only [MvPolynomial.smul_eq_C_mul, nsmul_eq_mul, smul_eq_mul]; ring

theorem torsion_curve_relation_derivative {D : Derivation ℂ polynomial_index_type_2 polynomial_index_type_2} {c : Fin 4 ⊕ Fin 4 → ℂ} (h : lie_filtration_condition Λ D c)
    (i : Fin 4) : D (coordinate_local_weight i ^ 2 - Polynomial.aeval (torsion_x_mem_valuation_subring i) (Λ.trace_mul_nilpotent_eq_zero i)) = 0 := by
  rw [map_sub, Derivation.leibniz_pow, Derivation.map_aeval, (h i).2.2.1, (h i).2.2.2]
  simp only [MvPolynomial.smul_eq_C_mul, nsmul_eq_mul, smul_eq_mul]; ring

theorem monic_division_comp (v w : Fin 4 → ℂ) (p : GeneratedDegreeBound) : Λ.exists_monic_division_degree_bound v (Λ.exists_monic_division_degree_bound w p) = Λ.exists_monic_division_degree_bound w (Λ.exists_monic_division_degree_bound v p) := by
  refine derivations_commute_of_commute_on_vars _ _ (fun k => ?_) p
  rcases fin_eight_cases k with ⟨i, rfl⟩ | ⟨i, rfl⟩
  · show Λ.exists_monic_division_degree_bound v (Λ.exists_monic_division_degree_bound w (definable_exists_coordinates i)) = Λ.exists_monic_division_degree_bound w (Λ.exists_monic_division_degree_bound v (definable_exists_coordinates i))
    rw [PolynomialDifferentiation.coordinate_weight_eq, PolynomialDifferentiation.coordinate_weight_eq, Derivation.map_smul, Derivation.map_smul, derivation_two_mul, derivation_two_mul,
      PolynomialDifferentiation.aeval_derivative_formula, PolynomialDifferentiation.aeval_derivative_formula]
    simp only [MvPolynomial.smul_eq_C_mul]; ring
  · show Λ.exists_monic_division_degree_bound v (Λ.exists_monic_division_degree_bound w (integer_constraint_entry i)) = Λ.exists_monic_division_degree_bound w (Λ.exists_monic_division_degree_bound v (integer_constraint_entry i))
    rw [PolynomialDifferentiation.aeval_derivative_formula, PolynomialDifferentiation.aeval_derivative_formula, Derivation.map_smul, Derivation.map_smul, Derivation.map_aeval,
      Derivation.map_aeval, PolynomialDifferentiation.coordinate_weight_eq, PolynomialDifferentiation.coordinate_weight_eq]
    simp only [MvPolynomial.smul_eq_C_mul]; ring

theorem constraint_square_residual_zero (v : Fin 4 → ℂ) (i : Fin 4) :
    Λ.exists_monic_division_degree_bound v (integer_constraint_entry i ^ 2 - Polynomial.aeval (definable_exists_coordinates i) (Λ.trace_mul_nilpotent_eq_zero i)) = 0 := by
  rw [map_sub, Derivation.leibniz_pow, Derivation.map_aeval, PolynomialDifferentiation.coordinate_weight_eq, PolynomialDifferentiation.aeval_derivative_formula]
  simp only [MvPolynomial.smul_eq_C_mul, nsmul_eq_mul, smul_eq_mul]; ring

theorem spec_coordinate_variable (Q : Fin 8 → ℂ) (i : Fin 4) : spec Q (coordinate_variable i) = definable_exists_coordinates i := by simp [spec, coordinate_variable, definable_exists_coordinates]
theorem spec_directional_valuation (Q : Fin 8 → ℂ) (i : Fin 4) : spec Q (directional_valuation i) = integer_constraint_entry i := by simp [spec, directional_valuation, integer_constraint_entry]
theorem spec_torsion_coordinate (Q : Fin 8 → ℂ) (i : Fin 4) : spec Q (torsion_x_mem_valuation_subring i) = C (Q (Fin.castAdd 4 i)) := by
  simp [spec, torsion_x_mem_valuation_subring]
theorem spec_local_weight (Q : Fin 8 → ℂ) (i : Fin 4) : spec Q (coordinate_local_weight i) = C (Q (Fin.natAdd 4 i)) := by
  simp [spec, coordinate_local_weight]

theorem spec_derivation_variable (Q : Fin 8 → ℂ) (v : Fin 4 → ℂ) (k : Fin 8 ⊕ Fin 8) :
    spec Q (weierstrass_derivation Λ v (X k)) = Λ.exists_monic_division_degree_bound v (spec Q (X k)) := by
  rcases k with k | k <;> rcases fin_eight_cases k with ⟨i, rfl⟩ | ⟨i, rfl⟩
  · show spec Q (weierstrass_derivation Λ v (coordinate_variable i)) = Λ.exists_monic_division_degree_bound v (spec Q (coordinate_variable i))
    rw [directional_deriv_coordinate, spec_coordinate_variable, PolynomialDifferentiation.coordinate_weight_eq, map_smul, map_mul, spec_directional_valuation, map_ofNat]
  · show spec Q (weierstrass_derivation Λ v (directional_valuation i)) = Λ.exists_monic_division_degree_bound v (spec Q (directional_valuation i))
    rw [directional_deriv_valuation, spec_directional_valuation, PolynomialDifferentiation.aeval_derivative_formula, map_smul, ← Polynomial.aeval_algHom_apply, spec_coordinate_variable]
  · show spec Q (weierstrass_derivation Λ v (torsion_x_mem_valuation_subring i)) = Λ.exists_monic_division_degree_bound v (spec Q (torsion_x_mem_valuation_subring i))
    rw [directional_deriv_torsion_eq_zero, spec_torsion_coordinate, map_zero, MvPolynomial.derivation_C]
  · show spec Q (weierstrass_derivation Λ v (coordinate_local_weight i)) = Λ.exists_monic_division_degree_bound v (spec Q (coordinate_local_weight i))
    rw [directional_deriv_weight_eq_zero, spec_local_weight, map_zero, MvPolynomial.derivation_C]

theorem spec_commutes_with_derivation (Q : Fin 8 → ℂ) (v : Fin 4 → ℂ) (h : polynomial_index_type_2) :
    spec Q (weierstrass_derivation Λ v h) = Λ.exists_monic_division_degree_bound v (spec Q h) := by
  induction h using MvPolynomial.induction_on with
  | C a =>
    rw [MvPolynomial.derivation_C, map_zero, MvPolynomial.algHom_C, Derivation.map_algebraMap]
  | add p q hp hq =>
    rw [map_add, map_add, hp, hq, map_add, map_add]
  | mul_X p k hp =>
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, map_add, map_mul, map_mul, spec_derivation_variable, hp,
      map_mul, Derivation.leibniz, smul_eq_mul, smul_eq_mul]

def eval_point_pair (P Q : Fin 8 → ℂ) : polynomial_index_type_2 →ₐ[ℂ] ℂ := MvPolynomial.aeval (Sum.elim P Q)

theorem aeval_spec_eq_pair_eval (P Q : Fin 8 → ℂ) (h : polynomial_index_type_2) :
    MvPolynomial.aeval P (spec Q h) = eval_point_pair P Q h := by
  have e : (MvPolynomial.aeval P).comp (spec Q) = eval_point_pair P Q := by
    apply MvPolynomial.algHom_ext
    intro k
    rcases k with k | k <;> simp [spec, eval_point_pair]
  exact DFunLike.congr_fun e h

theorem weierstrass_cubic_shift {A : Type} [CommRing A] [Algebra ℂ A] (i : Fin 4) (t : A) :
    Polynomial.aeval t (Λ.trace_mul_nilpotent_eq_zero i) = (t + algebraMap ℂ A (exists_adjoin_generator_smul_sq l / 3)) ^ 3 -
      algebraMap ℂ A ((Λ.eval_sum_elim_eq_algebra_map_mul i).g₂ / 4) * (t + algebraMap ℂ A (exists_adjoin_generator_smul_sq l / 3)) -
        algebraMap ℂ A ((Λ.eval_sum_elim_eq_algebra_map_mul i).g₃ / 4) := by
  simp [PeriodPairCorrespondence.trace_mul_nilpotent_eq_zero, eventually_cubic_difference_relation]

theorem weierstrass_cubic_relation {A : Type} [CommRing A] [Algebra ℂ A] (i : Fin 4) (t : A) :
    Polynomial.aeval t (Polynomial.derivative (Λ.trace_mul_nilpotent_eq_zero i)) =
      3 * (t + algebraMap ℂ A (exists_adjoin_generator_smul_sq l / 3)) ^ 2 - algebraMap ℂ A ((Λ.eval_sum_elim_eq_algebra_map_mul i).g₂ / 4) := by
  simp only [PeriodPairCorrespondence.trace_mul_nilpotent_eq_zero, eventually_cubic_difference_relation, Polynomial.derivative_sub, Polynomial.derivative_pow,
    Polynomial.derivative_add, Polynomial.derivative_X, Polynomial.derivative_C,
    Polynomial.derivative_mul, map_sub, map_mul, map_add, map_pow, Polynomial.aeval_X,
    Polynomial.aeval_C, map_natCast, Nat.cast_ofNat, Nat.reduceSub, zero_mul, mul_zero, add_zero,
    sub_zero, mul_one, zero_add, map_ofNat]

def exists_continuous_polynomial_divided_difference (i : Fin 4) : polynomial_index_type_2 := coordinate_variable i - torsion_x_mem_valuation_subring i

def complex_parameter_index (l : ℂ) (i : Fin 4) : polynomial_index_type_2 :=
  -(directional_valuation i * exists_continuous_polynomial_divided_difference i ^ 3 + (directional_valuation i - coordinate_local_weight i) * (four_point_parameter l i - coordinate_variable i * exists_continuous_polynomial_divided_difference i ^ 2))

theorem constant_eq_three_mul_third : (C (exists_adjoin_generator_smul_sq l) : polynomial_index_type_2) = 3 * C (exists_adjoin_generator_smul_sq l / 3) := by
  rw [← map_ofNat (C : ℂ →+* polynomial_index_type_2) 3, ← map_mul]
  congr 1
  ring

theorem four_point_derivative_identity {D : Derivation ℂ polynomial_index_type_2 polynomial_index_type_2} {c : Fin 4 ⊕ Fin 4 → ℂ} (h : lie_filtration_condition Λ D c) (i : Fin 4) :
    exists_continuous_polynomial_divided_difference i * D (four_point_parameter l i) - 2 * four_point_parameter l i * D (exists_continuous_polynomial_divided_difference i) -
        2 * C (c (Sum.inl i) + c (Sum.inr i)) * complex_parameter_index l i =
      (2 * (C (c (Sum.inl i)) - C (c (Sum.inr i))) * (coordinate_local_weight i - directional_valuation i)) *
          (directional_valuation i ^ 2 - Polynomial.aeval (coordinate_variable i) (Λ.trace_mul_nilpotent_eq_zero i)) -
        (2 * (C (c (Sum.inl i)) - C (c (Sum.inr i))) * (coordinate_local_weight i - directional_valuation i)) *
          (coordinate_local_weight i ^ 2 - Polynomial.aeval (torsion_x_mem_valuation_subring i) (Λ.trace_mul_nilpotent_eq_zero i)) := by
  simp only [four_point_parameter, exists_continuous_polynomial_divided_difference, complex_parameter_index, map_sub, map_add, map_neg, Derivation.leibniz, Derivation.leibniz_pow,
    MvPolynomial.derivation_C, smul_eq_mul, nsmul_eq_mul, (h i).1, (h i).2.1, (h i).2.2.1,
    (h i).2.2.2, MvPolynomial.smul_eq_C_mul, Nat.cast_ofNat, Nat.reduceSub, pow_one, mul_zero,
    zero_mul, add_zero, zero_add]
  simp only [weierstrass_cubic_shift, weierstrass_cubic_relation, MvPolynomial.algebraMap_eq, constant_eq_three_mul_third, map_add]
  ring

theorem four_point_cubic_identity {D : Derivation ℂ polynomial_index_type_2 polynomial_index_type_2} {c : Fin 4 ⊕ Fin 4 → ℂ} (h : lie_filtration_condition Λ D c) (i : Fin 4) :
    exists_continuous_polynomial_divided_difference i * D (complex_parameter_index l i) - 3 * complex_parameter_index l i * D (exists_continuous_polynomial_divided_difference i) -
        C (c (Sum.inl i) + c (Sum.inr i)) *
          (3 * (four_point_parameter l i + C (exists_adjoin_generator_smul_sq l / 3) * exists_continuous_polynomial_divided_difference i ^ 2) ^ 2 - C ((Λ.eval_sum_elim_eq_algebra_map_mul i).g₂ / 4) * exists_continuous_polynomial_divided_difference i ^ 4) =
      ((-3) * (C ((Λ.eval_sum_elim_eq_algebra_map_mul i).g₃ / 4)) * (C (c (Sum.inl i))) + (-3) * (C (c (Sum.inr i))) * (C (exists_adjoin_generator_smul_sq l / 3))^3 + (-3) * (C (c (Sum.inr i))) * (torsion_x_mem_valuation_subring i)^3 + (-3) * (C (c (Sum.inr i))) * (directional_valuation i)^2 + (3) * (C ((Λ.eval_sum_elim_eq_algebra_map_mul i).g₃ / 4)) * (C (c (Sum.inr i))) + (3) * (C (c (Sum.inr i))) * (coordinate_variable i)^3 + (3) * (C (c (Sum.inl i))) * (C (exists_adjoin_generator_smul_sq l / 3))^3 + (3) * (C (c (Sum.inl i))) * (directional_valuation i)^2 + (-9) * (C (c (Sum.inr i))) * (torsion_x_mem_valuation_subring i) * (C (exists_adjoin_generator_smul_sq l / 3))^2 + (-6) * (C (c (Sum.inr i))) * (C (exists_adjoin_generator_smul_sq l / 3)) * (torsion_x_mem_valuation_subring i)^2 + (-6) * (C (c (Sum.inr i))) * (torsion_x_mem_valuation_subring i) * (coordinate_variable i)^2 + (-6) * (C (c (Sum.inl i))) * (coordinate_local_weight i) * (directional_valuation i) + (-3) * (C ((Λ.eval_sum_elim_eq_algebra_map_mul i).g₂ / 4)) * (C (c (Sum.inl i))) * (C (exists_adjoin_generator_smul_sq l / 3)) + (-3) * (C ((Λ.eval_sum_elim_eq_algebra_map_mul i).g₂ / 4)) * (C (c (Sum.inl i))) * (torsion_x_mem_valuation_subring i) + (-3) * (C (c (Sum.inl i))) * (C (exists_adjoin_generator_smul_sq l / 3)) * (coordinate_variable i)^2 + (-3) * (C (c (Sum.inl i))) * (torsion_x_mem_valuation_subring i) * (coordinate_variable i)^2 + (3) * (C ((Λ.eval_sum_elim_eq_algebra_map_mul i).g₂ / 4)) * (C (c (Sum.inr i))) * (C (exists_adjoin_generator_smul_sq l / 3)) + (3) * (C ((Λ.eval_sum_elim_eq_algebra_map_mul i).g₂ / 4)) * (C (c (Sum.inr i))) * (torsion_x_mem_valuation_subring i) + (3) * (C (c (Sum.inr i))) * (C (exists_adjoin_generator_smul_sq l / 3)) * (coordinate_variable i)^2 + (3) * (C (c (Sum.inr i))) * (coordinate_variable i) * (torsion_x_mem_valuation_subring i)^2 + (6) * (C (c (Sum.inr i))) * (coordinate_local_weight i) * (directional_valuation i) + (6) * (C (c (Sum.inl i))) * (C (exists_adjoin_generator_smul_sq l / 3)) * (torsion_x_mem_valuation_subring i)^2 + (6) * (C (c (Sum.inl i))) * (coordinate_variable i) * (torsion_x_mem_valuation_subring i)^2 + (9) * (C (c (Sum.inl i))) * (torsion_x_mem_valuation_subring i) * (C (exists_adjoin_generator_smul_sq l / 3))^2 + (-6) * (C (c (Sum.inr i))) * (C (exists_adjoin_generator_smul_sq l / 3)) * (torsion_x_mem_valuation_subring i) * (coordinate_variable i) + (6) * (C (c (Sum.inl i))) * (C (exists_adjoin_generator_smul_sq l / 3)) * (torsion_x_mem_valuation_subring i) * (coordinate_variable i)) * (directional_valuation i ^ 2 - Polynomial.aeval (coordinate_variable i) (Λ.trace_mul_nilpotent_eq_zero i)) +
        ((-3) * (C ((Λ.eval_sum_elim_eq_algebra_map_mul i).g₃ / 4)) * (C (c (Sum.inr i))) + (-3) * (C (c (Sum.inl i))) * (C (exists_adjoin_generator_smul_sq l / 3))^3 + (-3) * (C (c (Sum.inl i))) * (coordinate_variable i)^3 + (-3) * (C (c (Sum.inl i))) * (coordinate_local_weight i)^2 + (3) * (C ((Λ.eval_sum_elim_eq_algebra_map_mul i).g₃ / 4)) * (C (c (Sum.inl i))) + (3) * (C (c (Sum.inr i))) * (C (exists_adjoin_generator_smul_sq l / 3))^3 + (3) * (C (c (Sum.inr i))) * (coordinate_local_weight i)^2 + (3) * (C (c (Sum.inl i))) * (torsion_x_mem_valuation_subring i)^3 + (-9) * (C (c (Sum.inl i))) * (coordinate_variable i) * (C (exists_adjoin_generator_smul_sq l / 3))^2 + (-6) * (C (c (Sum.inr i))) * (coordinate_local_weight i) * (directional_valuation i) + (-6) * (C (c (Sum.inl i))) * (C (exists_adjoin_generator_smul_sq l / 3)) * (coordinate_variable i)^2 + (-6) * (C (c (Sum.inl i))) * (coordinate_variable i) * (torsion_x_mem_valuation_subring i)^2 + (-3) * (C ((Λ.eval_sum_elim_eq_algebra_map_mul i).g₂ / 4)) * (C (c (Sum.inr i))) * (C (exists_adjoin_generator_smul_sq l / 3)) + (-3) * (C ((Λ.eval_sum_elim_eq_algebra_map_mul i).g₂ / 4)) * (C (c (Sum.inr i))) * (coordinate_variable i) + (-3) * (C (c (Sum.inr i))) * (C (exists_adjoin_generator_smul_sq l / 3)) * (torsion_x_mem_valuation_subring i)^2 + (-3) * (C (c (Sum.inr i))) * (coordinate_variable i) * (torsion_x_mem_valuation_subring i)^2 + (3) * (C ((Λ.eval_sum_elim_eq_algebra_map_mul i).g₂ / 4)) * (C (c (Sum.inl i))) * (C (exists_adjoin_generator_smul_sq l / 3)) + (3) * (C ((Λ.eval_sum_elim_eq_algebra_map_mul i).g₂ / 4)) * (C (c (Sum.inl i))) * (coordinate_variable i) + (3) * (C (c (Sum.inl i))) * (C (exists_adjoin_generator_smul_sq l / 3)) * (torsion_x_mem_valuation_subring i)^2 + (3) * (C (c (Sum.inl i))) * (torsion_x_mem_valuation_subring i) * (coordinate_variable i)^2 + (6) * (C (c (Sum.inr i))) * (C (exists_adjoin_generator_smul_sq l / 3)) * (coordinate_variable i)^2 + (6) * (C (c (Sum.inr i))) * (torsion_x_mem_valuation_subring i) * (coordinate_variable i)^2 + (6) * (C (c (Sum.inl i))) * (coordinate_local_weight i) * (directional_valuation i) + (9) * (C (c (Sum.inr i))) * (coordinate_variable i) * (C (exists_adjoin_generator_smul_sq l / 3))^2 + (-6) * (C (c (Sum.inl i))) * (C (exists_adjoin_generator_smul_sq l / 3)) * (torsion_x_mem_valuation_subring i) * (coordinate_variable i) + (6) * (C (c (Sum.inr i))) * (C (exists_adjoin_generator_smul_sq l / 3)) * (torsion_x_mem_valuation_subring i) * (coordinate_variable i)) * (coordinate_local_weight i ^ 2 - Polynomial.aeval (torsion_x_mem_valuation_subring i) (Λ.trace_mul_nilpotent_eq_zero i)) := by
  simp only [four_point_parameter, exists_continuous_polynomial_divided_difference, complex_parameter_index, map_sub, map_add, map_neg, Derivation.leibniz, Derivation.leibniz_pow,
    MvPolynomial.derivation_C, smul_eq_mul, nsmul_eq_mul, (h i).1, (h i).2.1, (h i).2.2.1,
    (h i).2.2.2, MvPolynomial.smul_eq_C_mul, Nat.cast_ofNat, Nat.reduceSub, pow_one, mul_zero,
    zero_mul, add_zero, zero_add]
  simp only [weierstrass_cubic_shift, weierstrass_cubic_relation, MvPolynomial.algebraMap_eq, constant_eq_three_mul_third, map_add]
  ring

end NormalizedDerivationPair

theorem period_pair_difference_formula (L : PeriodPair) (c a b : ℂ) (ha : a ∉ L.lattice) (hb : b ∉ L.lattice)
    (hab : a + b ∉ L.lattice) (eva_108 : U.shifted_weierstrass_value L c a ≠ U.shifted_weierstrass_value L c b) :
    U.shifted_weierstrass_value L c (a + b) = ((U.period_pair_function L a - U.period_pair_function L b) / (U.shifted_weierstrass_value L c a - U.shifted_weierstrass_value L c b)) ^ 2 - c -
        U.shifted_weierstrass_value L c a - U.shifted_weierstrass_value L c b ∧
      U.period_pair_function L (a + b) = -((U.period_pair_function L a - U.period_pair_function L b) / (U.shifted_weierstrass_value L c a - U.shifted_weierstrass_value L c b) *
        (U.shifted_weierstrass_value L c (a + b) - U.shifted_weierstrass_value L c a) + U.period_pair_function L a) := by
  have key := (weierstrass_analytic_differential_condition L c).1 a b
  rw [AnalyticWeierstrass.weierstrass_marked_value_relation L c ha, AnalyticWeierstrass.weierstrass_marked_value_relation L c hb, AnalyticWeierstrass.weierstrass_marked_value_relation L c hab,
    WeierstrassCurve.Affine.Point.add_of_X_ne eva_108] at key
  simp only [WeierstrassCurve.Affine.Point.some.injEq] at key
  obtain ⟨shifted_commutator_sandwich_eq_zero, mul_106⟩ := key
  rw [WeierstrassCurve.Affine.slope_of_X_ne eva_108] at shifted_commutator_sandwich_eq_zero mul_106
  have k1' : U.shifted_weierstrass_value L c (a + b) = ((U.period_pair_function L a - U.period_pair_function L b) / (U.shifted_weierstrass_value L c a - U.shifted_weierstrass_value L c b)) ^ 2 - c -
      U.shifted_weierstrass_value L c a - U.shifted_weierstrass_value L c b := by
    rw [shifted_commutator_sandwich_eq_zero]; simp only [WeierstrassCurve.Affine.addX, U.period_weierstrass_curve]; ring
  refine ⟨k1', ?_⟩
  rw [mul_106, WeierstrassCurve.Affine.addY, WeierstrassCurve.Affine.negAddY, ← shifted_commutator_sandwich_eq_zero,
    WeierstrassCurve.Affine.negY]
  simp only [U.period_weierstrass_curve]; ring

section TorusCoordinateRealization

variable {l : ℂ} (Λ : PeriodPairCorrespondence l)

theorem weierstrass_p_add (i : Fin 4) (a b : ℂ) (ha : a ∉ (Λ.eval_sum_elim_eq_algebra_map_mul i).lattice) (hb : b ∉ (Λ.eval_sum_elim_eq_algebra_map_mul i).lattice)
    (hab : a + b ∉ (Λ.eval_sum_elim_eq_algebra_map_mul i).lattice) (eva_108 : Λ.period_coordinate_eq_ratio i a ≠ Λ.period_coordinate_eq_ratio i b) :
    Λ.period_coordinate_eq_ratio i (a + b) = ((Λ.weierstrass_function_component i a - Λ.weierstrass_function_component i b) ^ 2 - (exists_adjoin_generator_smul_sq l + Λ.period_coordinate_eq_ratio i a + Λ.period_coordinate_eq_ratio i b) *
        (Λ.period_coordinate_eq_ratio i a - Λ.period_coordinate_eq_ratio i b) ^ 2) * ((Λ.period_coordinate_eq_ratio i a - Λ.period_coordinate_eq_ratio i b)⁻¹) ^ 2 ∧
      Λ.weierstrass_function_component i (a + b) = -(Λ.weierstrass_function_component i a * (Λ.period_coordinate_eq_ratio i a - Λ.period_coordinate_eq_ratio i b) ^ 3 + (Λ.weierstrass_function_component i a - Λ.weierstrass_function_component i b) *
        (((Λ.weierstrass_function_component i a - Λ.weierstrass_function_component i b) ^ 2 - (exists_adjoin_generator_smul_sq l + Λ.period_coordinate_eq_ratio i a + Λ.period_coordinate_eq_ratio i b) * (Λ.period_coordinate_eq_ratio i a - Λ.period_coordinate_eq_ratio i b) ^ 2) -
          Λ.period_coordinate_eq_ratio i a * (Λ.period_coordinate_eq_ratio i a - Λ.period_coordinate_eq_ratio i b) ^ 2)) * ((Λ.period_coordinate_eq_ratio i a - Λ.period_coordinate_eq_ratio i b)⁻¹) ^ 3 := by
  obtain ⟨h1, h2⟩ := period_pair_difference_formula (Λ.eval_sum_elim_eq_algebra_map_mul i) (exists_adjoin_generator_smul_sq l) a b ha hb hab eva_108
  have hd : Λ.period_coordinate_eq_ratio i a - Λ.period_coordinate_eq_ratio i b ≠ 0 := sub_ne_zero.mpr eva_108
  have e1 : Λ.period_coordinate_eq_ratio i (a + b) = ((Λ.weierstrass_function_component i a - Λ.weierstrass_function_component i b) / (Λ.period_coordinate_eq_ratio i a - Λ.period_coordinate_eq_ratio i b)) ^ 2 - exists_adjoin_generator_smul_sq l -
      Λ.period_coordinate_eq_ratio i a - Λ.period_coordinate_eq_ratio i b := h1
  have e2 : Λ.weierstrass_function_component i (a + b) = -((Λ.weierstrass_function_component i a - Λ.weierstrass_function_component i b) / (Λ.period_coordinate_eq_ratio i a - Λ.period_coordinate_eq_ratio i b) *
      (Λ.period_coordinate_eq_ratio i (a + b) - Λ.period_coordinate_eq_ratio i a) + Λ.weierstrass_function_component i a) := h2
  refine ⟨?_, ?_⟩
  · rw [e1]; field_simp; ring
  · rw [e2, e1]; field_simp; ring

theorem period_component_sq_eq_eval (i : Fin 4) (w : ℂ) (hw : w ∉ (Λ.eval_sum_elim_eq_algebra_map_mul i).lattice) :
    Λ.weierstrass_function_component i w ^ 2 = Polynomial.eval (Λ.period_coordinate_eq_ratio i w) (Λ.trace_mul_nilpotent_eq_zero i) :=
  (PolynomialDifferentiation.eval_shifted_weierstrass_cubic _ _ _ hw).symm

end TorusCoordinateRealization

end

end residue_matrix_condition_6.WeierstrassPolynomials_1.WeierstrassEquation_1

namespace residue_matrix_condition_6.WeierstrassPolynomials_1.WeierstrassEquation_1

open residue_matrix_condition_6.WeierstrassPolynomials_1 residue_matrix_condition_6.WeierstrassPolynomials_1.Z MvPolynomial

noncomputable section

def power_series_coordinates (l : ℂ) (J : Finset (Fin 4)) {n : ℕ} (Ω : polynomial_index_type_2 →+* MvPowerSeries (Fin n) ℂ) :
    Fin 8 → MvPowerSeries (Fin n) ℂ := fun k =>
  Fin.addCases (motive := fun _ => MvPowerSeries (Fin n) ℂ)
    (fun i => if i ∈ J then Ω (four_point_parameter l i) * (Ω (exists_continuous_polynomial_divided_difference i))⁻¹ ^ 2 else Ω (torsion_x_mem_valuation_subring i))
    (fun i => if i ∈ J then Ω (complex_parameter_index l i) * (Ω (exists_continuous_polynomial_divided_difference i))⁻¹ ^ 3 else Ω (coordinate_local_weight i)) k

def power_series_substitution (l : ℂ) (J : Finset (Fin 4)) {n : ℕ} (Ω : polynomial_index_type_2 →+* MvPowerSeries (Fin n) ℂ) :
    GeneratedDegreeBound →ₐ[ℂ] MvPowerSeries (Fin n) ℂ :=
  MvPolynomial.aeval (power_series_coordinates l J Ω)

section subspace_weight

variable {l : ℂ} (Λ : PeriodPairCorrespondence l) {n : ℕ} (J : Finset (Fin 4))

def paired_representation_even_theta_condition : Ideal polynomial_index_type_2 :=
  Ideal.span {p | (∃ i ∈ J, p = directional_valuation i ^ 2 - Polynomial.aeval (coordinate_variable i) (Λ.trace_mul_nilpotent_eq_zero i)) ∨
    ∃ i, p = coordinate_local_weight i ^ 2 - Polynomial.aeval (torsion_x_mem_valuation_subring i) (Λ.trace_mul_nilpotent_eq_zero i)}

theorem weierstrass_relation_mem_ideal {i : Fin 4} (hi : i ∈ J) : directional_valuation i ^ 2 - Polynomial.aeval (coordinate_variable i) (Λ.trace_mul_nilpotent_eq_zero i) ∈ paired_representation_even_theta_condition Λ J :=
  Ideal.subset_span (Or.inl ⟨i, hi, rfl⟩)

theorem mem_even_theta (i : Fin 4) : coordinate_local_weight i ^ 2 - Polynomial.aeval (torsion_x_mem_valuation_subring i) (Λ.trace_mul_nilpotent_eq_zero i) ∈ paired_representation_even_theta_condition Λ J :=
  Ideal.subset_span (Or.inr ⟨i, rfl⟩)


theorem eval_torsion_coordinate (Ω : polynomial_index_type_2 →+* MvPowerSeries (Fin n) ℂ) (i : Fin 4) :
    power_series_substitution l J Ω (definable_exists_coordinates i) = if i ∈ J then Ω (four_point_parameter l i) * (Ω (exists_continuous_polynomial_divided_difference i))⁻¹ ^ 2 else Ω (torsion_x_mem_valuation_subring i) := by
  unfold power_series_substitution definable_exists_coordinates
  rw [MvPolynomial.aeval_X]
  simp only [power_series_coordinates, Fin.addCases_left]

theorem eval_local_weight (Ω : polynomial_index_type_2 →+* MvPowerSeries (Fin n) ℂ) (i : Fin 4) :
    power_series_substitution l J Ω (integer_constraint_entry i) = if i ∈ J then Ω (complex_parameter_index l i) * (Ω (exists_continuous_polynomial_divided_difference i))⁻¹ ^ 3 else Ω (coordinate_local_weight i) := by
  unfold power_series_substitution integer_constraint_entry
  rw [MvPolynomial.aeval_X]
  simp only [power_series_coordinates, Fin.addCases_right]

theorem coordinate_derivation_comparison (Ω : polynomial_index_type_2 →+* MvPowerSeries (Fin n) ℂ)
    (directional_and_weierstrass_derivations : Fin n → Derivation ℂ polynomial_index_type_2 polynomial_index_type_2) (c : Fin n → Fin 4 ⊕ Fin 4 → ℂ)
    (vec : Fin n → Fin 4 → ℂ) (hCD : ∀ j, lie_filtration_condition Λ (directional_and_weierstrass_derivations j) (c j))
    (weierstrass_root_parameters : ∀ j i, vec j i = c j (Sum.inl i) + c j (Sum.inr i))
    (hoff : ∀ j, ∀ i ∉ J, c j (Sum.inl i) = 0)
    (h_mem_2487 : ∀ j H, MvPowerSeries.pderiv j (Ω H) = Ω (directional_and_weierstrass_derivations j H))
    (h_arg_7804 : ∀ a, Ω (C a) = algebraMap ℂ _ a) (h_loc_5765 : ∀ p ∈ paired_representation_even_theta_condition Λ J, Ω p = 0)
    (hu : ∀ i ∈ J, MvPowerSeries.constantCoeff (Ω (exists_continuous_polynomial_divided_difference i)) ≠ 0) (j : Fin n) (b : GeneratedDegreeBound) :
    MvPowerSeries.pderiv j (power_series_substitution l J Ω b) = power_series_substitution l J Ω (Λ.exists_monic_division_degree_bound (vec j) b) := by
  have gen : ∀ k, MvPowerSeries.pderiv j (power_series_substitution l J Ω (X k)) =
      power_series_substitution l J Ω (Λ.exists_monic_division_degree_bound (vec j) (X k)) := by
    intro k
    rcases fin_eight_cases k with ⟨i, rfl⟩ | ⟨i, rfl⟩
    · have hk : (X (Fin.castAdd 4 i) : GeneratedDegreeBound) = definable_exists_coordinates i := rfl
      rw [hk, PolynomialDifferentiation.coordinate_weight_eq, map_smul, map_mul, map_ofNat, eval_torsion_coordinate, eval_local_weight]
      by_cases hi : i ∈ J
      · rw [if_pos hi, if_pos hi]
        have hinv : Ω (exists_continuous_polynomial_divided_difference i) * (Ω (exists_continuous_polynomial_divided_difference i))⁻¹ = 1 := MvPowerSeries.mul_inv_cancel _ (hu i hi)
        have mem : exists_continuous_polynomial_divided_difference i * directional_and_weierstrass_derivations j (four_point_parameter l i) - 2 * four_point_parameter l i * directional_and_weierstrass_derivations j (exists_continuous_polynomial_divided_difference i) -
            2 * C (c j (Sum.inl i) + c j (Sum.inr i)) * complex_parameter_index l i ∈ paired_representation_even_theta_condition Λ J := by
          rw [four_point_derivative_identity Λ (hCD j) i]
          exact Ideal.sub_mem _ (Ideal.mul_mem_left _ _ (weierstrass_relation_mem_ideal Λ J hi))
            (Ideal.mul_mem_left _ _ (mem_even_theta Λ J i))
        have key := h_loc_5765 _ mem
        simp only [map_sub, map_mul, map_ofNat, h_arg_7804] at key
        rw [Derivation.leibniz, Derivation.leibniz_pow, MvPowerSeries.pderiv_inv', h_mem_2487, h_mem_2487,
          weierstrass_root_parameters j i]
        simp only [smul_eq_mul, nsmul_eq_mul, Algebra.smul_def, Nat.cast_ofNat, Nat.reduceSub,
          pow_one] at key ⊢
        linear_combination ((Ω (exists_continuous_polynomial_divided_difference i))⁻¹ ^ 3) * key +
          (-(Ω (directional_and_weierstrass_derivations j (four_point_parameter l i))) * (Ω (exists_continuous_polynomial_divided_difference i))⁻¹ ^ 2) * hinv
      · rw [if_neg hi, if_neg hi, h_mem_2487, (hCD j i).2.2.1, weierstrass_root_parameters, hoff j i hi, zero_add,
          MvPolynomial.smul_eq_C_mul, map_mul, h_arg_7804, map_mul, map_ofNat, Algebra.smul_def]
    · have hk : (X (Fin.natAdd 4 i) : GeneratedDegreeBound) = integer_constraint_entry i := rfl
      rw [hk, PolynomialDifferentiation.aeval_derivative_formula, map_smul, ← Polynomial.aeval_algHom_apply, eval_torsion_coordinate, eval_local_weight]
      by_cases hi : i ∈ J
      · rw [if_pos hi, if_pos hi, weierstrass_cubic_relation]
        have hinv : Ω (exists_continuous_polynomial_divided_difference i) * (Ω (exists_continuous_polynomial_divided_difference i))⁻¹ = 1 := MvPowerSeries.mul_inv_cancel _ (hu i hi)
        have mem : exists_continuous_polynomial_divided_difference i * directional_and_weierstrass_derivations j (complex_parameter_index l i) - 3 * complex_parameter_index l i * directional_and_weierstrass_derivations j (exists_continuous_polynomial_divided_difference i) -
            C (c j (Sum.inl i) + c j (Sum.inr i)) *
              (3 * (four_point_parameter l i + C (exists_adjoin_generator_smul_sq l / 3) * exists_continuous_polynomial_divided_difference i ^ 2) ^ 2 - C ((Λ.eval_sum_elim_eq_algebra_map_mul i).g₂ / 4) * exists_continuous_polynomial_divided_difference i ^ 4) ∈
              paired_representation_even_theta_condition Λ J := by
          rw [four_point_cubic_identity Λ (hCD j) i]
          exact Ideal.add_mem _ (Ideal.mul_mem_left _ _ (weierstrass_relation_mem_ideal Λ J hi))
            (Ideal.mul_mem_left _ _ (mem_even_theta Λ J i))
        have key := h_loc_5765 _ mem
        simp only [map_sub, map_mul, map_ofNat, map_add, map_pow, h_arg_7804] at key
        rw [Derivation.leibniz, Derivation.leibniz_pow, MvPowerSeries.pderiv_inv', h_mem_2487, h_mem_2487,
          weierstrass_root_parameters j i]
        simp only [smul_eq_mul, nsmul_eq_mul, Algebra.smul_def, Nat.cast_ofNat, Nat.reduceSub,
          map_add] at key ⊢
        linear_combination ((Ω (exists_continuous_polynomial_divided_difference i))⁻¹ ^ 4) * key +
          (-(algebraMap ℂ _ ((Λ.eval_sum_elim_eq_algebra_map_mul i).g₂ / 4)) * (algebraMap ℂ _ (c j (Sum.inl i)) +
              algebraMap ℂ _ (c j (Sum.inr i))) *
            ((Ω (exists_continuous_polynomial_divided_difference i)) ^ 3 * (Ω (exists_continuous_polynomial_divided_difference i))⁻¹ ^ 3 + (Ω (exists_continuous_polynomial_divided_difference i)) ^ 2 * (Ω (exists_continuous_polynomial_divided_difference i))⁻¹ ^ 2 +
              Ω (exists_continuous_polynomial_divided_difference i) * (Ω (exists_continuous_polynomial_divided_difference i))⁻¹ + 1) +
            3 * (algebraMap ℂ _ (exists_adjoin_generator_smul_sq l / 3)) ^ 2 * (algebraMap ℂ _ (c j (Sum.inl i)) +
              algebraMap ℂ _ (c j (Sum.inr i))) *
            ((Ω (exists_continuous_polynomial_divided_difference i)) ^ 3 * (Ω (exists_continuous_polynomial_divided_difference i))⁻¹ ^ 3 + (Ω (exists_continuous_polynomial_divided_difference i)) ^ 2 * (Ω (exists_continuous_polynomial_divided_difference i))⁻¹ ^ 2 +
              Ω (exists_continuous_polynomial_divided_difference i) * (Ω (exists_continuous_polynomial_divided_difference i))⁻¹ + 1) +
            6 * algebraMap ℂ _ (exists_adjoin_generator_smul_sq l / 3) * Ω (four_point_parameter l i) * (algebraMap ℂ _ (c j (Sum.inl i)) +
              algebraMap ℂ _ (c j (Sum.inr i))) *
              (Ω (exists_continuous_polynomial_divided_difference i) * (Ω (exists_continuous_polynomial_divided_difference i))⁻¹ ^ 3 + (Ω (exists_continuous_polynomial_divided_difference i))⁻¹ ^ 2) -
            Ω (directional_and_weierstrass_derivations j (complex_parameter_index l i)) * (Ω (exists_continuous_polynomial_divided_difference i))⁻¹ ^ 3) * hinv
      · rw [if_neg hi, if_neg hi, weierstrass_cubic_relation, h_mem_2487, (hCD j i).2.2.2, weierstrass_root_parameters, hoff j i hi, zero_add,
          MvPolynomial.smul_eq_C_mul, map_mul, h_arg_7804, weierstrass_cubic_relation]
        simp only [MvPolynomial.algebraMap_eq, map_sub, map_mul, map_pow, map_add, map_ofNat, h_arg_7804,
          Algebra.smul_def]
  induction b using MvPolynomial.induction_on with
  | C a =>
    rw [MvPolynomial.algHom_C, Derivation.map_algebraMap, MvPolynomial.derivation_C, map_zero]
  | add p q hp hq =>
    rw [map_add, map_add, hp, hq, map_add, map_add]
  | mul_X p k hp =>
    rw [map_mul, Derivation.leibniz, hp, gen k, Derivation.leibniz, smul_eq_mul, smul_eq_mul,
      smul_eq_mul, smul_eq_mul, map_add, map_mul, map_mul]

theorem constant_coeff_coordinate_series (Ω : polynomial_index_type_2 →+* MvPowerSeries (Fin n) ℂ) (R : Fin 8 → ℂ)
    (h : ∀ k, MvPowerSeries.constantCoeff (power_series_coordinates l J Ω k) = R k) (b : GeneratedDegreeBound) :
    MvPowerSeries.constantCoeff (power_series_substitution l J Ω b) = MvPolynomial.aeval R b := by
  have e : (MvPowerSeries.constantCoeff).comp (power_series_substitution l J Ω).toRingHom =
      (MvPolynomial.aeval R).toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro a
      simp [MvPowerSeries.algebraMap_apply]
    · intro k
      simp [power_series_substitution, h k]
  exact DFunLike.congr_fun e b

end subspace_weight

end

end residue_matrix_condition_6.WeierstrassPolynomials_1.WeierstrassEquation_1

namespace residue_matrix_condition_6.WeierstrassPolynomials_1.WeierstrassEquation_1

open residue_matrix_condition_6.WeierstrassPolynomials_1 residue_matrix_condition_6.WeierstrassPolynomials_1.Z MvPolynomial

noncomputable section

theorem derivation_taylor_series_smul {B : Type} [CommRing B] [Algebra ℂ B] {n : ℕ} (δ : Fin n → Derivation ℂ B B)
    (φ : B →ₐ[ℂ] ℂ) (a : ℂ) (b : B) :
    derivation_taylor_series_2 δ φ.toRingHom (a • b) = a • derivation_taylor_series_2 δ φ.toRingHom b := by
  ext μ
  rw [MvPowerSeries.coeff_smul]
  show derivation_taylor_series_2 δ φ.toRingHom (a • b) μ = a * derivation_taylor_series_2 δ φ.toRingHom b μ
  rw [MatrixSubspaces_2.derivation_taylor_series_apply, MatrixSubspaces_2.derivation_taylor_series_apply, MatrixSubspaces_2.iterated_derivation_smul_1]
  simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_smul, smul_eq_mul]

theorem taylor_map_constant {n : ℕ} (δ : Fin n → Derivation ℂ polynomial_index_type_2 polynomial_index_type_2) (φ : polynomial_index_type_2 →ₐ[ℂ] ℂ) (a : ℂ) :
    MatrixSubspaces_2.derivation_taylor_hom_1 δ φ.toRingHom (C a) = algebraMap ℂ _ a := by
  have e : (C a : polynomial_index_type_2) = a • 1 := by rw [MvPolynomial.smul_eq_C_mul, mul_one]
  rw [e]
  show derivation_taylor_series_2 δ φ.toRingHom (a • 1) = _
  rw [derivation_taylor_series_smul]
  show a • MatrixSubspaces_2.derivation_taylor_hom_1 δ φ.toRingHom 1 = _
  rw [map_one, Algebra.algebraMap_eq_smul_one]

def valuation_closure_polynomial_bound (k : ℕ) : MvPowerSeries (Fin (k + 2)) ℂ →+* MvPowerSeries (Fin k) ℂ :=
  (reduction_eq_one_iff k).comp (reduction_eq_one_iff (k + 1))

theorem restrict_derivation_taylor_series {B : Type} [CommRing B] [Algebra ℂ B] {k : ℕ} (δ : Fin (k + 2) → Derivation ℂ B B)
    (α : B →+* ℂ) (b : B) : valuation_closure_polynomial_bound k (derivation_taylor_series_2 δ α b) = derivation_taylor_series_2 (fun j => δ j.succ.succ) α b := by
  ext μ
  show derivation_taylor_series_2 δ α b (Finsupp.cons 0 (Finsupp.cons 0 μ)) = derivation_taylor_series_2 (fun j => δ j.succ.succ) α b μ
  unfold derivation_taylor_series_2
  rw [MatrixSubspaces_2.iterated_partial_derivative_eq_iterate_tail, MatrixSubspaces_2.iterated_partial_derivative_eq_iterate_tail]
  simp only [Finsupp.cons_zero, Finsupp.tail_cons, Function.iterate_zero, id, Fin.prod_univ_succ,
    Finsupp.cons_succ, Nat.factorial_zero, Nat.cast_one, one_mul]

section polynomial_direction_condition_1

variable {k : ℕ}

def bidegree_component_1 (a b : ℕ) (f : MvPowerSeries (Fin (k + 2)) ℂ) : MvPowerSeries (Fin (k + 2)) ℂ :=
  (⇑(MvPowerSeries.pderiv (0 : Fin (k + 2))))^[a]
    ((⇑(MvPowerSeries.pderiv ((0 : Fin (k + 1)).succ)))^[b] f)

def weierstrass_series_ideal (a b : ℕ) (g : MvPowerSeries (Fin (k + 2)) ℂ) : Ideal (MvPowerSeries (Fin (k + 2)) ℂ) :=
  Ideal.span {x | ∃ a' b', a' ≤ a ∧ b' ≤ b ∧ x = bidegree_component_1 a' b' g}

theorem weierstrass_series_ideal_mono {a b a' b' : ℕ} (ha : a ≤ a') (hb : b ≤ b') (g : MvPowerSeries (Fin (k + 2)) ℂ) :
    weierstrass_series_ideal a b g ≤ weierstrass_series_ideal a' b' g :=
  Ideal.span_mono fun _ ⟨a'', b'', h1, h2, hx⟩ => ⟨a'', b'', h1.trans ha, h2.trans hb, hx⟩

theorem power_series_partials_commute {σ : Type} (i j : σ) (f : MvPowerSeries σ ℂ) :
    MvPowerSeries.pderiv i (MvPowerSeries.pderiv j f) =
      MvPowerSeries.pderiv j (MvPowerSeries.pderiv i f) := by
  classical
  by_cases h : i = j
  · subst h; rfl
  ext μ
  simp only [MvPowerSeries.coeff_pderiv]
  rw [show μ + Finsupp.single i 1 + Finsupp.single j 1 = μ + Finsupp.single j 1 + Finsupp.single i 1
    by abel]
  simp only [Finsupp.add_apply, Finsupp.single_apply, if_neg h, if_neg (Ne.symm h), add_zero]
  ring

theorem first_partial_mem_series_ideal {a b : ℕ} {g x : MvPowerSeries (Fin (k + 2)) ℂ} (hx : x ∈ weierstrass_series_ideal a b g) :
    MvPowerSeries.pderiv (0 : Fin (k + 2)) x ∈ weierstrass_series_ideal (a + 1) b g := by
  induction hx using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨a', b', ha, hb, rfl⟩ := hy
    exact Ideal.subset_span ⟨a' + 1, b', by omega, hb, by
      simp only [bidegree_component_1, Function.iterate_succ_apply']⟩
  | zero => rw [map_zero]; exact Ideal.zero_mem _
  | add y w _ _ hy hw => rw [map_add]; exact Ideal.add_mem _ hy hw
  | smul r y hy' hy =>
    rw [smul_eq_mul, Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    exact Ideal.add_mem _ (Ideal.mul_mem_left _ _ hy)
      (Ideal.mul_mem_right _ _ (weierstrass_series_ideal_mono (Nat.le_succ a) le_rfl g hy'))

theorem second_partial_mem_series_ideal {a b : ℕ} {g x : MvPowerSeries (Fin (k + 2)) ℂ} (hx : x ∈ weierstrass_series_ideal a b g) :
    MvPowerSeries.pderiv ((0 : Fin (k + 1)).succ) x ∈ weierstrass_series_ideal a (b + 1) g := by
  induction hx using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨a', b', ha, hb, rfl⟩ := hy
    refine Ideal.subset_span ⟨a', b' + 1, ha, by omega, ?_⟩
    have hc : Function.Commute ⇑(MvPowerSeries.pderiv ((0 : Fin (k + 1)).succ))
        ⇑(MvPowerSeries.pderiv (0 : Fin (k + 2))) := fun f => power_series_partials_commute _ _ f
    simp only [bidegree_component_1]
    rw [(hc.iterate_right a') _, Function.iterate_succ_apply']
  | zero => rw [map_zero]; exact Ideal.zero_mem _
  | add y w _ _ hy hw => rw [map_add]; exact Ideal.add_mem _ hy hw
  | smul r y hy' hy =>
    rw [smul_eq_mul, Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    exact Ideal.add_mem _ (Ideal.mul_mem_left _ _ hy)
      (Ideal.mul_mem_right _ _ (weierstrass_series_ideal_mono le_rfl (Nat.le_succ b) g hy'))

theorem product_bidegree_mem_series_ideal (f g : MvPowerSeries (Fin (k + 2)) ℂ) (a b : ℕ) : bidegree_component_1 a b (f * g) ∈ weierstrass_series_ideal a b g := by
  have hb : ∀ b, (⇑(MvPowerSeries.pderiv ((0 : Fin (k + 1)).succ)))^[b] (f * g) ∈ weierstrass_series_ideal 0 b g := by
    intro b
    induction b with
    | zero =>
      exact Ideal.mul_mem_left _ f (Ideal.subset_span ⟨0, 0, le_rfl, le_rfl, rfl⟩)
    | succ b ih =>
      rw [Function.iterate_succ_apply']
      exact second_partial_mem_series_ideal ih
  induction a with
  | zero => exact hb b
  | succ a ih =>
    show (⇑(MvPowerSeries.pderiv (0 : Fin (k + 2))))^[a + 1] _ ∈ _
    rw [Function.iterate_succ_apply']
    exact first_partial_mem_series_ideal ih

theorem bidegree_product_mem_span (f g : MvPowerSeries (Fin (k + 2)) ℂ) (a b : ℕ) :
    valuation_closure_polynomial_bound k (bidegree_component_1 a b (f * g)) ∈
      Ideal.span {y | ∃ a' b', a' ≤ a ∧ b' ≤ b ∧ y = valuation_closure_polynomial_bound k (bidegree_component_1 a' b' g)} := by
  have h := Ideal.mem_map_of_mem (valuation_closure_polynomial_bound k) (product_bidegree_mem_series_ideal f g a b)
  rw [weierstrass_series_ideal, Ideal.map_span] at h
  refine Ideal.span_mono ?_ h
  rintro _ ⟨x, ⟨a', b', ha, hb, rfl⟩, rfl⟩
  exact ⟨a', b', ha, hb, rfl⟩

end polynomial_direction_condition_1

end

end residue_matrix_condition_6.WeierstrassPolynomials_1.WeierstrassEquation_1

namespace residue_matrix_condition_6.WeierstrassPolynomials_1.WeierstrassEquation_1

open residue_matrix_condition_6.WeierstrassPolynomials_1 residue_matrix_condition_6.WeierstrassPolynomials_1.Z MvPolynomial

noncomputable section

def subset_degree_index (J : Finset (Fin 4)) (D : ℕ) : polynomial_index_type_2 := ∏ i ∈ J, exists_continuous_polynomial_divided_difference i ^ (2 * D)

theorem weierstrass_invariant_degree_bound {l : ℂ} {n : ℕ} (Ω : polynomial_index_type_2 →+* MvPowerSeries (Fin n) ℂ)
    (h_arg_7804 : ∀ a, Ω (C a) = algebraMap ℂ _ a) (J : Finset (Fin 4)) (D : ℕ)
    (F : MvPolynomial (Fin 4) ℂ) (exists_weighted_homogeneous_monic_relation : ∀ i, F.degreeOf i < D)
    (hinv : ∀ i ∈ J, Ω (exists_continuous_polynomial_divided_difference i) * (Ω (exists_continuous_polynomial_divided_difference i))⁻¹ = 1) :
    Ω (FiniteScaleParameters l J D F) = Ω (subset_degree_index J D) * power_series_substitution l J Ω (weierstrass_coordinate_hom F) := by
  have hF : power_series_substitution l J Ω (weierstrass_coordinate_hom F) = ∑ μ ∈ F.support, algebraMap ℂ _ (F.coeff μ) *
      ∏ i, (power_series_coordinates l J Ω (Fin.castAdd 4 i)) ^ μ i := by
    rw [weierstrass_coordinate_hom, power_series_substitution, MvPolynomial.aeval_rename, MvPolynomial.aeval_def, MvPolynomial.eval₂_eq']
    rfl
  have hden : Ω (subset_degree_index J D) = ∏ i, (if i ∈ J then Ω (exists_continuous_polynomial_divided_difference i) ^ (2 * D) else 1) := by
    rw [subset_degree_index, map_prod, Finset.prod_ite_mem, Finset.univ_inter]
    simp only [map_pow]
  rw [hF, residue_matrix_condition_6.WeierstrassPolynomials_1.Z.FiniteScaleParameters, map_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun μ hμ => ?_)
  rw [map_mul, h_arg_7804, hden, map_prod]
  rw [show (∏ i, (if i ∈ J then Ω (exists_continuous_polynomial_divided_difference i) ^ (2 * D) else 1)) *
      (algebraMap ℂ _ (F.coeff μ) * ∏ i, power_series_coordinates l J Ω (Fin.castAdd 4 i) ^ μ i) =
      algebraMap ℂ _ (F.coeff μ) * ∏ i, ((if i ∈ J then Ω (exists_continuous_polynomial_divided_difference i) ^ (2 * D) else 1) *
        power_series_coordinates l J Ω (Fin.castAdd 4 i) ^ μ i) by rw [Finset.prod_mul_distrib]; ring]
  congr 1
  refine Finset.prod_congr rfl (fun i _ => ?_)
  have h_loc_12518 : μ i < D := lt_of_le_of_lt (MvPolynomial.monomial_le_degreeOf i hμ) (exists_weighted_homogeneous_monic_relation i)
  simp only [power_series_coordinates, Fin.addCases_left]
  split_ifs with hi
  · rw [map_mul, map_pow, map_pow]
    rw [show Ω (exists_continuous_polynomial_divided_difference i) ^ (2 * D) = Ω (exists_continuous_polynomial_divided_difference i) ^ (2 * D - 2 * μ i) * Ω (exists_continuous_polynomial_divided_difference i) ^ (2 * μ i) by
      rw [← pow_add]; congr 1; omega]
    have h1 := hinv i hi
    calc Ω (exists_continuous_polynomial_divided_difference i) ^ (2 * D - 2 * μ i) * Ω (four_point_parameter l i) ^ μ i
        = Ω (exists_continuous_polynomial_divided_difference i) ^ (2 * D - 2 * μ i) * Ω (four_point_parameter l i) ^ μ i *
            (Ω (exists_continuous_polynomial_divided_difference i) * (Ω (exists_continuous_polynomial_divided_difference i))⁻¹) ^ (2 * μ i) := by rw [h1, one_pow, mul_one]
      _ = _ := by ring
  · rw [map_pow, one_mul]

section Local

variable {l : ℂ} (Λ : PeriodPairCorrespondence l) {m : ℕ} (u : Fin m → Fin 4 → ℂ)

def germ_family : Fin (m + 2) → Fin 4 → ℂ := Fin.cons Λ.tez_100 (Fin.cons Λ.twm_100 u)

def coordinate_derivations : Fin (m + 2) → Derivation ℂ GeneratedDegreeBound GeneratedDegreeBound := fun j => Λ.exists_monic_division_degree_bound (germ_family Λ u j)

def exists_finite_coefficients_of_mem_adjoin : Fin (m + 2) → Fin 4 ⊕ Fin 4 → ℂ :=
  Fin.cons (Sum.elim 0 Λ.tez_100) (Fin.cons (Sum.elim 0 Λ.twm_100) (fun j => Sum.elim (u j) 0))

def directional_and_weierstrass_derivations : Fin (m + 2) → Derivation ℂ polynomial_index_type_2 polynomial_index_type_2 :=
  Fin.cons (directional_derivation Λ Λ.tez_100) (Fin.cons (directional_derivation Λ Λ.twm_100) (fun j => weierstrass_derivation Λ (u j)))

theorem coordinate_derivation_compatibility (j : Fin (m + 2)) : lie_filtration_condition Λ (directional_and_weierstrass_derivations Λ u j) (exists_finite_coefficients_of_mem_adjoin Λ u j) := by
  refine Fin.cases ?_ (fun j => Fin.cases ?_ (fun j => ?_) j) j
  · simp only [directional_and_weierstrass_derivations, exists_finite_coefficients_of_mem_adjoin, Fin.cons_zero]; exact lie_filtration_directional_derivation Λ Λ.tez_100
  · simp only [directional_and_weierstrass_derivations, exists_finite_coefficients_of_mem_adjoin, Fin.cons_zero, Fin.cons_succ]; exact lie_filtration_directional_derivation Λ Λ.twm_100
  · simp only [directional_and_weierstrass_derivations, exists_finite_coefficients_of_mem_adjoin, Fin.cons_succ]; exact horizontal_lie_filtration Λ (u j)

theorem coordinate_vector_sum (j : Fin (m + 2)) (i : Fin 4) :
    germ_family Λ u j i = exists_finite_coefficients_of_mem_adjoin Λ u j (Sum.inl i) + exists_finite_coefficients_of_mem_adjoin Λ u j (Sum.inr i) := by
  refine Fin.cases ?_ (fun j => Fin.cases ?_ (fun j => ?_) j) j <;>
    simp [germ_family, exists_finite_coefficients_of_mem_adjoin, Fin.cons_zero, Fin.cons_succ]

theorem coordinate_vector_zero_off_support (J : Finset (Fin 4)) (hu : ∀ j, u j ∈ coordinate_subspace J) (j : Fin (m + 2)) :
    ∀ i ∉ J, exists_finite_coefficients_of_mem_adjoin Λ u j (Sum.inl i) = 0 := by
  intro i hi
  refine Fin.cases ?_ (fun j => Fin.cases ?_ (fun j => ?_) j) j
  · simp [exists_finite_coefficients_of_mem_adjoin]
  · simp [exists_finite_coefficients_of_mem_adjoin]
  · simp only [exists_finite_coefficients_of_mem_adjoin, Fin.cons_succ, Sum.elim_inl]; exact hu j i hi

theorem lifted_coordinate_derivations_commute (i j : Fin (m + 2)) (b : polynomial_index_type_2) :
    directional_and_weierstrass_derivations Λ u i (directional_and_weierstrass_derivations Λ u j b) = directional_and_weierstrass_derivations Λ u j (directional_and_weierstrass_derivations Λ u i b) :=
  lie_derivations_commute Λ (coordinate_derivation_compatibility Λ u i) (coordinate_derivation_compatibility Λ u j) b

theorem coordinate_derivations_commute_2 (i j : Fin (m + 2)) (b : GeneratedDegreeBound) : coordinate_derivations Λ u i (coordinate_derivations Λ u j b) = coordinate_derivations Λ u j (coordinate_derivations Λ u i b) :=
  monic_division_comp Λ _ _ b

def point_pair_series_hom (P Q : Fin 8 → ℂ) : polynomial_index_type_2 →+* MvPowerSeries (Fin (m + 2)) ℂ :=
  MatrixSubspaces_2.derivation_taylor_hom_1 (directional_and_weierstrass_derivations Λ u) (eval_point_pair P Q).toRingHom

def parameter_series_hom (R : Fin 8 → ℂ) : GeneratedDegreeBound →+* MvPowerSeries (Fin (m + 2)) ℂ :=
  MatrixSubspaces_2.derivation_taylor_hom_1 (coordinate_derivations Λ u) (MvPolynomial.aeval R).toRingHom

theorem point_pair_series_commutes_derivation (P Q : Fin 8 → ℂ) (j : Fin (m + 2)) (H : polynomial_index_type_2) :
    MvPowerSeries.pderiv j (point_pair_series_hom Λ u P Q H) = point_pair_series_hom Λ u P Q (directional_and_weierstrass_derivations Λ u j H) :=
  pderiv_derivation_taylor_series _ (lifted_coordinate_derivations_commute Λ u) _ j H

theorem evaluation_commutes_coordinate_derivation (R : Fin 8 → ℂ) (j : Fin (m + 2)) (b : GeneratedDegreeBound) :
    MvPowerSeries.pderiv j (parameter_series_hom Λ u R b) = parameter_series_hom Λ u R (coordinate_derivations Λ u j b) :=
  pderiv_derivation_taylor_series _ (coordinate_derivations_commute_2 Λ u) _ j b

theorem constant_coeff_point_pair_series (P Q : Fin 8 → ℂ) (H : polynomial_index_type_2) :
    MvPowerSeries.constantCoeff (point_pair_series_hom Λ u P Q H) = eval_point_pair P Q H :=
  constant_coeff_derivation_taylor_series _ _ H

theorem constant_coeff_lifted_series (R : Fin 8 → ℂ) (b : GeneratedDegreeBound) :
    MvPowerSeries.constantCoeff (parameter_series_hom Λ u R b) = MvPolynomial.aeval R b :=
  constant_coeff_derivation_taylor_series _ _ b

theorem eval_point_pair_left (P Q : Fin 8 → ℂ) (i : Fin 4) : eval_point_pair P Q (coordinate_variable i) = P (Fin.castAdd 4 i) := by
  simp [eval_point_pair, coordinate_variable]
theorem eval_point_pair_directional (P Q : Fin 8 → ℂ) (i : Fin 4) : eval_point_pair P Q (directional_valuation i) = P (Fin.natAdd 4 i) := by
  simp [eval_point_pair, directional_valuation]
theorem eval_point_pair_right (P Q : Fin 8 → ℂ) (i : Fin 4) : eval_point_pair P Q (torsion_x_mem_valuation_subring i) = Q (Fin.castAdd 4 i) := by
  simp [eval_point_pair, torsion_x_mem_valuation_subring]
theorem eval_point_pair_right_shift (P Q : Fin 8 → ℂ) (i : Fin 4) : eval_point_pair P Q (coordinate_local_weight i) = Q (Fin.natAdd 4 i) := by
  simp [eval_point_pair, coordinate_local_weight]

theorem point_pair_curve_relation (J : Finset (Fin 4)) (P Q : Fin 8 → ℂ)
    (hP : ∀ i ∈ J, P (Fin.natAdd 4 i) ^ 2 = Polynomial.eval (P (Fin.castAdd 4 i)) (Λ.trace_mul_nilpotent_eq_zero i))
    (hQ : ∀ i, Q (Fin.natAdd 4 i) ^ 2 = Polynomial.eval (Q (Fin.castAdd 4 i)) (Λ.trace_mul_nilpotent_eq_zero i)) :
    ∀ p ∈ paired_representation_even_theta_condition Λ J, point_pair_series_hom Λ u P Q p = 0 := by
  have hle : paired_representation_even_theta_condition Λ J ≤ RingHom.ker (point_pair_series_hom Λ u P Q) := by
    rw [paired_representation_even_theta_condition, Ideal.span_le]
    rintro p (⟨i, hi, rfl⟩ | ⟨i, rfl⟩)
    · rw [SetLike.mem_coe, RingHom.mem_ker]
      refine derivation_taylor_series_eq_zero _ _ _ (fun j => coordinate_curve_relation_derivative Λ (coordinate_derivation_compatibility Λ u j) i) ?_
      show eval_point_pair P Q _ = 0
      rw [map_sub, map_pow, ← Polynomial.aeval_algHom_apply, eval_point_pair_left, eval_point_pair_directional,
        Polynomial.coe_aeval_eq_eval, hP i hi, sub_self]
    · rw [SetLike.mem_coe, RingHom.mem_ker]
      refine derivation_taylor_series_eq_zero _ _ _ (fun j => torsion_curve_relation_derivative Λ (coordinate_derivation_compatibility Λ u j) i) ?_
      show eval_point_pair P Q _ = 0
      rw [map_sub, map_pow, ← Polynomial.aeval_algHom_apply, eval_point_pair_right, eval_point_pair_right_shift,
        Polynomial.coe_aeval_eq_eval, hQ i, sub_self]
  exact fun p hp => hle hp

theorem eval_point_pair_sub (P Q : Fin 8 → ℂ) (i : Fin 4) :
    eval_point_pair P Q (exists_continuous_polynomial_divided_difference i) = P (Fin.castAdd 4 i) - Q (Fin.castAdd 4 i) := by
  rw [exists_continuous_polynomial_divided_difference, map_sub, eval_point_pair_left, eval_point_pair_right]

theorem point_pair_specialization_identity (J : Finset (Fin 4)) (hu : ∀ j, u j ∈ coordinate_subspace J) (P Q R : Fin 8 → ℂ)
    (hP : ∀ i ∈ J, P (Fin.natAdd 4 i) ^ 2 = Polynomial.eval (P (Fin.castAdd 4 i)) (Λ.trace_mul_nilpotent_eq_zero i))
    (hQ : ∀ i, Q (Fin.natAdd 4 i) ^ 2 = Polynomial.eval (Q (Fin.castAdd 4 i)) (Λ.trace_mul_nilpotent_eq_zero i))
    (eva_108 : ∀ i ∈ J, P (Fin.castAdd 4 i) ≠ Q (Fin.castAdd 4 i))
    (h_loc_15028 : ∀ i ∈ J, R (Fin.castAdd 4 i) = eval_point_pair P Q (four_point_parameter l i) * (eval_point_pair P Q (exists_continuous_polynomial_divided_difference i))⁻¹ ^ 2)
    (h_le_1430 : ∀ i ∈ J, R (Fin.natAdd 4 i) = eval_point_pair P Q (complex_parameter_index l i) * (eval_point_pair P Q (exists_continuous_polynomial_divided_difference i))⁻¹ ^ 3)
    (hoff : ∀ i ∉ J, R (Fin.castAdd 4 i) = Q (Fin.castAdd 4 i) ∧
      R (Fin.natAdd 4 i) = Q (Fin.natAdd 4 i)) (b : GeneratedDegreeBound) :
    power_series_substitution l J (point_pair_series_hom Λ u P Q) b = parameter_series_hom Λ u R b := by
  have hu0 : ∀ i ∈ J, MvPowerSeries.constantCoeff (point_pair_series_hom Λ u P Q (exists_continuous_polynomial_divided_difference i)) ≠ 0 := by
    intro i hi
    rw [constant_coeff_point_pair_series, eval_point_pair_sub]
    exact sub_ne_zero.mpr (eva_108 i hi)
  have hgen : ∀ k, MvPowerSeries.constantCoeff (power_series_coordinates l J (point_pair_series_hom Λ u P Q) k) = R k := by
    intro k
    rcases fin_eight_cases k with ⟨i, rfl⟩ | ⟨i, rfl⟩
    · simp only [power_series_coordinates, Fin.addCases_left]
      split_ifs with hi
      · rw [map_mul, map_pow, MvPowerSeries.constantCoeff_inv, constant_coeff_point_pair_series, constant_coeff_point_pair_series, h_loc_15028 i hi]
      · rw [constant_coeff_point_pair_series, eval_point_pair_right, (hoff i hi).1]
    · simp only [power_series_coordinates, Fin.addCases_right]
      split_ifs with hi
      · rw [map_mul, map_pow, MvPowerSeries.constantCoeff_inv, constant_coeff_point_pair_series, constant_coeff_point_pair_series, h_le_1430 i hi]
      · rw [constant_coeff_point_pair_series, eval_point_pair_right_shift, (hoff i hi).2]
  refine taylor_series_of_partial_equations (fun j => ⇑(Λ.exists_monic_division_degree_bound (germ_family Λ u j))) _ _ (fun j b => ?_)
    (fun j b => evaluation_commutes_coordinate_derivation Λ u R j b) (fun b => ?_) b
  · exact coordinate_derivation_comparison Λ J (point_pair_series_hom Λ u P Q) (directional_and_weierstrass_derivations Λ u) (exists_finite_coefficients_of_mem_adjoin Λ u) (germ_family Λ u) (coordinate_derivation_compatibility Λ u) (coordinate_vector_sum Λ u)
      (coordinate_vector_zero_off_support Λ u J hu) (point_pair_series_commutes_derivation Λ u P Q) (taylor_map_constant _ _) (point_pair_curve_relation Λ u J P Q hP hQ) hu0 j b
  · rw [constant_coeff_coordinate_series J (point_pair_series_hom Λ u P Q) R hgen, constant_coeff_lifted_series]

theorem taylor_series_spec_pair (P Q : Fin 8 → ℂ) (H : polynomial_index_type_2) :
    valuation_closure_polynomial_bound m (point_pair_series_hom Λ u P Q H) =
      derivation_taylor_series_2 (fun j => Λ.exists_monic_division_degree_bound (u j)) (MvPolynomial.aeval P).toRingHom (spec Q H) := by
  show valuation_closure_polynomial_bound m (derivation_taylor_series_2 (directional_and_weierstrass_derivations Λ u) (eval_point_pair P Q).toRingHom H) = _
  rw [restrict_derivation_taylor_series]
  have hδ : (fun j : Fin m => directional_and_weierstrass_derivations Λ u j.succ.succ) = fun j => weierstrass_derivation Λ (u j) := by
    funext j; simp [directional_and_weierstrass_derivations, Fin.cons_succ]
  rw [hδ]
  ext μ
  show derivation_taylor_series_2 _ _ H μ = derivation_taylor_series_2 _ _ (spec Q H) μ
  unfold derivation_taylor_series_2
  rw [iterated_derivation_map_1 (fun j => Λ.exists_monic_division_degree_bound (u j)) (fun j => weierstrass_derivation Λ (u j)) (spec Q)
    (fun j b => spec_commutes_with_derivation Λ Q (u j) b)]
  congr 1
  exact (aeval_spec_eq_pair_eval P Q _).symm

theorem taylor_series_coordinate_eval (R : Fin 8 → ℂ) (b : GeneratedDegreeBound) :
    valuation_closure_polynomial_bound m (parameter_series_hom Λ u R b) = derivation_taylor_series_2 (fun j => Λ.exists_monic_division_degree_bound (u j)) (MvPolynomial.aeval R).toRingHom b := by
  show valuation_closure_polynomial_bound m (derivation_taylor_series_2 (coordinate_derivations Λ u) (MvPolynomial.aeval R).toRingHom b) = _
  rw [restrict_derivation_taylor_series]
  have hδ : (fun j : Fin m => coordinate_derivations Λ u j.succ.succ) = fun j => Λ.exists_monic_division_degree_bound (u j) := by
    funext j; simp [coordinate_derivations, germ_family, Fin.cons_succ]
  rw [hδ]

theorem point_pair_series_bidegree (P Q : Fin 8 → ℂ) (κ : Fin 2 → ℕ) (H : polynomial_index_type_2) :
    point_pair_series_hom Λ u P Q (shift_polynomial_index Λ κ H) = bidegree_component_1 (κ 0) (κ 1) (point_pair_series_hom Λ u P Q H) := by
  have h0 : ∀ x, MvPowerSeries.pderiv (0 : Fin (m + 2)) (point_pair_series_hom Λ u P Q x) =
      point_pair_series_hom Λ u P Q (directional_derivation Λ Λ.tez_100 x) := fun x => by
    rw [point_pair_series_commutes_derivation]; simp [directional_and_weierstrass_derivations, Fin.cons_zero]
  have h1 : ∀ x, MvPowerSeries.pderiv ((0 : Fin (m + 1)).succ) (point_pair_series_hom Λ u P Q x) =
      point_pair_series_hom Λ u P Q (directional_derivation Λ Λ.twm_100 x) := fun x => by
    rw [point_pair_series_commutes_derivation]; simp [directional_and_weierstrass_derivations, Fin.cons_zero, Fin.cons_succ]
  simp only [bidegree_component_1]
  rw [iterate_semiconj_apply _ _ _ h1 (κ 1) H, iterate_semiconj_apply _ _ _ h0 (κ 0)]
  rfl

theorem transformed_series_bidegree (R : Fin 8 → ℂ) (κ : Fin 2 → ℕ) (b : GeneratedDegreeBound) :
    parameter_series_hom Λ u R (Λ.transform_generated_degree κ b) = bidegree_component_1 (κ 0) (κ 1) (parameter_series_hom Λ u R b) := by
  have h0 : ∀ x, MvPowerSeries.pderiv (0 : Fin (m + 2)) (parameter_series_hom Λ u R x) =
      parameter_series_hom Λ u R (Λ.exists_monic_division_degree_bound Λ.tez_100 x) := fun x => by
    rw [evaluation_commutes_coordinate_derivation]; simp [coordinate_derivations, germ_family, Fin.cons_zero]
  have h1 : ∀ x, MvPowerSeries.pderiv ((0 : Fin (m + 1)).succ) (parameter_series_hom Λ u R x) =
      parameter_series_hom Λ u R (Λ.exists_monic_division_degree_bound Λ.twm_100 x) := fun x => by
    rw [evaluation_commutes_coordinate_derivation]; simp [coordinate_derivations, germ_family, Fin.cons_zero, Fin.cons_succ]
  simp only [bidegree_component_1]
  rw [iterate_semiconj_apply _ _ _ h1 (κ 1) b, iterate_semiconj_apply _ _ _ h0 (κ 0)]
  rfl

end Local

end

end residue_matrix_condition_6.WeierstrassPolynomials_1.WeierstrassEquation_1

namespace residue_matrix_condition_6.WeierstrassPolynomials_1.WeierstrassEquation_1

open residue_matrix_condition_6.WeierstrassPolynomials_1 residue_matrix_condition_6.WeierstrassPolynomials_1.Z MvPolynomial

noncomputable section

theorem not_mem_lattice_of_two_mul_not_mem {L : PeriodPair} {w : ℂ} (h : 2 * w ∉ L.lattice) : w ∉ L.lattice := by
  intro hw
  apply h
  rw [two_mul]
  exact L.lattice.add_mem hw hw

theorem period_pair_addition_identity {l : ℂ} (P Q : Fin 8 → ℂ) (i : Fin 4) :
    eval_point_pair P Q (four_point_parameter l i) = (P (Fin.natAdd 4 i) - Q (Fin.natAdd 4 i)) ^ 2 -
      (exists_adjoin_generator_smul_sq l + P (Fin.castAdd 4 i) + Q (Fin.castAdd 4 i)) *
        (P (Fin.castAdd 4 i) - Q (Fin.castAdd 4 i)) ^ 2 := by
  rw [four_point_parameter]
  simp only [map_sub, map_mul, map_pow, map_add, eval_point_pair_left, eval_point_pair_directional, eval_point_pair_right, eval_point_pair_right_shift,
    MvPolynomial.algHom_C, Algebra.algebraMap_self, RingHom.id_apply]

theorem point_difference_factorization {l : ℂ} (P Q : Fin 8 → ℂ) (i : Fin 4) :
    eval_point_pair P Q (complex_parameter_index l i) = -(P (Fin.natAdd 4 i) * (P (Fin.castAdd 4 i) - Q (Fin.castAdd 4 i)) ^ 3 +
      (P (Fin.natAdd 4 i) - Q (Fin.natAdd 4 i)) *
        (((P (Fin.natAdd 4 i) - Q (Fin.natAdd 4 i)) ^ 2 -
          (exists_adjoin_generator_smul_sq l + P (Fin.castAdd 4 i) + Q (Fin.castAdd 4 i)) *
            (P (Fin.castAdd 4 i) - Q (Fin.castAdd 4 i)) ^ 2) -
          P (Fin.castAdd 4 i) * (P (Fin.castAdd 4 i) - Q (Fin.castAdd 4 i)) ^ 2)) := by
  rw [complex_parameter_index]
  simp only [map_neg, map_add, map_mul, map_pow, map_sub, eval_point_pair_left, eval_point_pair_directional, eval_point_pair_right_shift,
    eval_point_pair_sub, period_pair_addition_identity]

theorem period_pair_degree_bound {l : ℂ} (Λ : PeriodPairCorrespondence l) (F : MvPolynomial (Fin 4) ℂ) (D n : ℕ) (p : Ideal GeneratedDegreeBound)
    (J : Finset (Fin 4)) (Γ : Finset (Fin 4 → ℂ)) (p1 : Fin 4 → ℂ) {m : ℕ}
    (u : Fin m → Fin 4 → ℂ) (exists_weighted_homogeneous_monic_relation : ∀ i, F.degreeOf i < D) (h_mem_1419 : ∀ j, u j ∈ coordinate_subspace J)
    (hΓ : ∀ γ ∈ Γ, γ ∈ coordinate_subspace J) (hgen : GeneralPosition_1 Λ p J Γ p1) (γ : Fin 4 → ℂ) (hγ : γ ∈ Γ)
    (z : Fin 4 → ℂ) (hz : SmallRangeSequence Λ p J Γ p1 z) :
    (∀ κ : Fin 2 → ℕ, κ 0 + κ 1 ≤ n →
      series_of_degree_bound Λ u (p1 + γ) (spec (Λ.exists_bounded_degree_map (z - p1)) (shift_polynomial_index Λ κ (FiniteScaleParameters l J D F))) ∈
        translated_series_ideal Λ F n p J Γ p1 u γ) ∧
    (∀ b ∈ polynomial_level_ideal Λ F n, series_of_degree_bound Λ u (z + γ) b ∈
      Ideal.span (series_of_degree_bound Λ u (p1 + γ) '' generated_degree_set Λ F D n p J Γ p1)) := by
  have h_loc_21416 : admissible_complex_quadruple Λ (z + γ) := (hz.2.2 γ hγ).1
  have hP : ∀ i ∈ J, Λ.exists_bounded_degree_map (p1 + γ) (Fin.natAdd 4 i) ^ 2 =
      Polynomial.eval (Λ.exists_bounded_degree_map (p1 + γ) (Fin.castAdd 4 i)) (Λ.trace_mul_nilpotent_eq_zero i) := by
    intro i hi
    rw [PolynomialDifferentiation.period_coordinate_cast_add, PolynomialDifferentiation.period_component_apply]
    exact period_component_sq_eq_eval Λ i _ (not_mem_lattice_of_two_mul_not_mem ((hgen.2 i hi).1 γ hγ))
  have hQ : ∀ i, Λ.exists_bounded_degree_map (z - p1) (Fin.natAdd 4 i) ^ 2 =
      Polynomial.eval (Λ.exists_bounded_degree_map (z - p1) (Fin.castAdd 4 i)) (Λ.trace_mul_nilpotent_eq_zero i) := by
    intro i
    rw [PolynomialDifferentiation.period_coordinate_cast_add, PolynomialDifferentiation.period_component_apply]
    exact period_component_sq_eq_eval Λ i _ (hz.2.1 i)
  have eva_108 : ∀ i ∈ J, Λ.exists_bounded_degree_map (p1 + γ) (Fin.castAdd 4 i) ≠ Λ.exists_bounded_degree_map (z - p1) (Fin.castAdd 4 i) := by
    intro i hi
    rw [PolynomialDifferentiation.period_coordinate_cast_add, PolynomialDifferentiation.period_coordinate_cast_add]
    exact (hz.2.2 γ hγ).2 i hi
  have hsum : ∀ i, (z + γ) i = (p1 + γ) i + (z - p1) i := fun i => by
    simp only [Pi.add_apply, Pi.sub_apply]; ring
  have h_loc_5022 := fun i (hi : i ∈ J) => weierstrass_p_add Λ i ((p1 + γ) i) ((z - p1) i)
    (not_mem_lattice_of_two_mul_not_mem ((hgen.2 i hi).1 γ hγ)) (hz.2.1 i) (by rw [← hsum]; exact h_loc_21416 i)
    ((hz.2.2 γ hγ).2 i hi)
  have h_loc_15028 : ∀ i ∈ J, Λ.exists_bounded_degree_map (z + γ) (Fin.castAdd 4 i) =
      eval_point_pair (Λ.exists_bounded_degree_map (p1 + γ)) (Λ.exists_bounded_degree_map (z - p1)) (four_point_parameter l i) *
        (eval_point_pair (Λ.exists_bounded_degree_map (p1 + γ)) (Λ.exists_bounded_degree_map (z - p1)) (exists_continuous_polynomial_divided_difference i))⁻¹ ^ 2 := by
    intro i hi
    rw [period_pair_addition_identity, eval_point_pair_sub]
    simp only [PolynomialDifferentiation.period_coordinate_cast_add, PolynomialDifferentiation.period_component_apply]
    rw [hsum, (h_loc_5022 i hi).1]
  have h_le_1430 : ∀ i ∈ J, Λ.exists_bounded_degree_map (z + γ) (Fin.natAdd 4 i) =
      eval_point_pair (Λ.exists_bounded_degree_map (p1 + γ)) (Λ.exists_bounded_degree_map (z - p1)) (complex_parameter_index l i) *
        (eval_point_pair (Λ.exists_bounded_degree_map (p1 + γ)) (Λ.exists_bounded_degree_map (z - p1)) (exists_continuous_polynomial_divided_difference i))⁻¹ ^ 3 := by
    intro i hi
    rw [point_difference_factorization, eval_point_pair_sub]
    simp only [PolynomialDifferentiation.period_coordinate_cast_add, PolynomialDifferentiation.period_component_apply]
    rw [hsum, (h_loc_5022 i hi).2]
  have hoff : ∀ i ∉ J, Λ.exists_bounded_degree_map (z + γ) (Fin.castAdd 4 i) = Λ.exists_bounded_degree_map (z - p1) (Fin.castAdd 4 i) ∧
      Λ.exists_bounded_degree_map (z + γ) (Fin.natAdd 4 i) = Λ.exists_bounded_degree_map (z - p1) (Fin.natAdd 4 i) := by
    intro i hi
    have h_loc_4694 : γ i = 0 := hΓ γ hγ i hi
    have hpi : p1 i = 0 := hgen.1 i hi
    have e : (z + γ) i = (z - p1) i := by simp [h_loc_4694, hpi]
    refine ⟨?_, ?_⟩
    · rw [PolynomialDifferentiation.period_coordinate_cast_add, PolynomialDifferentiation.period_coordinate_cast_add, e]
    · rw [PolynomialDifferentiation.period_component_apply, PolynomialDifferentiation.period_component_apply, e]
  have h_loc_22055 := point_pair_specialization_identity Λ u J h_mem_1419 _ _ _ hP hQ eva_108 h_loc_15028 h_le_1430 hoff
  have h_mem_2252 : ∀ i ∈ J, point_pair_series_hom Λ u (Λ.exists_bounded_degree_map (p1 + γ)) (Λ.exists_bounded_degree_map (z - p1)) (exists_continuous_polynomial_divided_difference i) *
      (point_pair_series_hom Λ u (Λ.exists_bounded_degree_map (p1 + γ)) (Λ.exists_bounded_degree_map (z - p1)) (exists_continuous_polynomial_divided_difference i))⁻¹ = 1 := fun i hi =>
    MvPowerSeries.mul_inv_cancel _ (by rw [constant_coeff_point_pair_series, eval_point_pair_sub]; exact sub_ne_zero.mpr (eva_108 i hi))
  have hnum := weierstrass_invariant_degree_bound (l := l) (point_pair_series_hom Λ u (Λ.exists_bounded_degree_map (p1 + γ)) (Λ.exists_bounded_degree_map (z - p1))) (taylor_map_constant _ _) J D F
    exists_weighted_homogeneous_monic_relation h_mem_2252
  rw [h_loc_22055] at hnum
  have h_loc_14399 : MvPowerSeries.constantCoeff
      (point_pair_series_hom Λ u (Λ.exists_bounded_degree_map (p1 + γ)) (Λ.exists_bounded_degree_map (z - p1)) (subset_degree_index J D)) ≠ 0 := by
    rw [constant_coeff_point_pair_series, subset_degree_index, map_prod]
    exact Finset.prod_ne_zero_iff.mpr fun i hi => by
      rw [map_pow, eval_point_pair_sub]; exact pow_ne_zero _ (sub_ne_zero.mpr (eva_108 i hi))
  have h_loc_4709 := MvPowerSeries.mul_inv_cancel _ h_loc_14399
  have h_loc_1767 : parameter_series_hom Λ u (Λ.exists_bounded_degree_map (z + γ)) (weierstrass_coordinate_hom F) =
      (point_pair_series_hom Λ u (Λ.exists_bounded_degree_map (p1 + γ)) (Λ.exists_bounded_degree_map (z - p1)) (subset_degree_index J D))⁻¹ *
        point_pair_series_hom Λ u (Λ.exists_bounded_degree_map (p1 + γ)) (Λ.exists_bounded_degree_map (z - p1)) (FiniteScaleParameters l J D F) := by
    rw [hnum]
    linear_combination (-(parameter_series_hom Λ u (Λ.exists_bounded_degree_map (z + γ)) (weierstrass_coordinate_hom F))) * h_loc_4709
  have h_loc_5202 : ∀ H, series_of_degree_bound Λ u (p1 + γ) (spec (Λ.exists_bounded_degree_map (z - p1)) H) =
      valuation_closure_polynomial_bound m (point_pair_series_hom Λ u (Λ.exists_bounded_degree_map (p1 + γ)) (Λ.exists_bounded_degree_map (z - p1)) H) := fun H =>
    (taylor_series_spec_pair Λ u _ _ H).symm
  have h_loc_3017 : ∀ b, series_of_degree_bound Λ u (z + γ) b = valuation_closure_polynomial_bound m (parameter_series_hom Λ u (Λ.exists_bounded_degree_map (z + γ)) b) := fun b =>
    (taylor_series_coordinate_eval Λ u _ b).symm
  have h_loc_1026 : ∀ a' b', valuation_closure_polynomial_bound m (bidegree_component_1 a' b' (parameter_series_hom Λ u (Λ.exists_bounded_degree_map (z + γ)) (weierstrass_coordinate_hom F))) =
      series_of_degree_bound Λ u (z + γ) (Λ.transform_generated_degree ![a', b'] (weierstrass_coordinate_hom F)) := by
    intro a' b'
    have h2 := transformed_series_bidegree Λ u (Λ.exists_bounded_degree_map (z + γ)) ![a', b'] (weierstrass_coordinate_hom F)
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at h2
    rw [h_loc_3017, h2]
  have h_le_1245 : ∀ a' b', valuation_closure_polynomial_bound m (bidegree_component_1 a' b' (point_pair_series_hom Λ u (Λ.exists_bounded_degree_map (p1 + γ)) (Λ.exists_bounded_degree_map (z - p1)) (FiniteScaleParameters l J D F))) =
      series_of_degree_bound Λ u (p1 + γ) (spec (Λ.exists_bounded_degree_map (z - p1)) (shift_polynomial_index Λ ![a', b'] (FiniteScaleParameters l J D F))) := by
    intro a' b'
    have h2 := point_pair_series_bidegree Λ u (Λ.exists_bounded_degree_map (p1 + γ)) (Λ.exists_bounded_degree_map (z - p1)) ![a', b'] (FiniteScaleParameters l J D F)
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at h2
    rw [h_loc_5202, h2]
  refine ⟨fun κ hκ => ?_, fun b hb => ?_⟩
  · rw [h_loc_5202, point_pair_series_bidegree, hnum]
    refine Ideal.span_le.mpr ?_ (bidegree_product_mem_span _ _ _ _)
    rintro _ ⟨a', b', ha, hb, rfl⟩
    rw [h_loc_1026]
    refine Ideal.subset_span ⟨z, _, hz, ?_, rfl⟩
    unfold polynomial_level_ideal
    exact Ideal.mem_sup_right (Ideal.subset_span ⟨![a', b'], by simp; omega, rfl⟩)
  · unfold polynomial_level_ideal at hb
    obtain ⟨y, hy, w, hw, rfl⟩ := Submodule.mem_sup.mp hb
    have hE : ∀ c, series_of_degree_bound Λ u (z + γ) c =
        MatrixSubspaces_2.derivation_taylor_hom_1 (fun j => Λ.exists_monic_division_degree_bound (u j)) (MvPolynomial.aeval (Λ.exists_bounded_degree_map (z + γ))).toRingHom c :=
      fun c => rfl
    rw [hE, map_add]
    have hy0 : MatrixSubspaces_2.derivation_taylor_hom_1 (fun j => Λ.exists_monic_division_degree_bound (u j))
        (MvPolynomial.aeval (Λ.exists_bounded_degree_map (z + γ))).toRingHom y = 0 := by
      have hle : derivation_commutator_identity Λ ≤ RingHom.ker (MatrixSubspaces_2.derivation_taylor_hom_1 (fun j => Λ.exists_monic_division_degree_bound (u j))
          (MvPolynomial.aeval (Λ.exists_bounded_degree_map (z + γ))).toRingHom) := by
        rw [derivation_commutator_identity, Ideal.span_le]
        rintro _ ⟨i, rfl⟩
        rw [SetLike.mem_coe, RingHom.mem_ker]
        refine derivation_taylor_series_eq_zero _ _ _ (fun j => constraint_square_residual_zero Λ (u j) i) ?_
        exact weierstrass_polynomial_derivative l Λ (z + γ) h_loc_21416 _ (Ideal.subset_span ⟨i, rfl⟩)
      exact hle hy
    rw [hy0, zero_add]
    have is_unit_of_matrix_base_change := Ideal.mem_map_of_mem (MatrixSubspaces_2.derivation_taylor_hom_1 (fun j => Λ.exists_monic_division_degree_bound (u j))
      (MvPolynomial.aeval (Λ.exists_bounded_degree_map (z + γ))).toRingHom) hw
    rw [Ideal.map_span] at is_unit_of_matrix_base_change
    refine Ideal.span_le.mpr ?_ is_unit_of_matrix_base_change
    rintro _ ⟨s, ⟨κ, hκ, rfl⟩, rfl⟩
    rw [← hE, h_loc_3017, transformed_series_bidegree, h_loc_1767]
    refine Ideal.span_le.mpr ?_ (bidegree_product_mem_span _ _ _ _)
    rintro _ ⟨a', b', ha, hb', rfl⟩
    rw [h_le_1245]
    refine Ideal.subset_span ⟨_, ⟨![a', b'], z, by simp; omega, hz, rfl⟩, rfl⟩

end

end residue_matrix_condition_6.WeierstrassPolynomials_1.WeierstrassEquation_1

namespace residue_matrix_condition_6.WeierstrassPolynomials_1

theorem weierstrass_polynomial_identity_4 : residue_matrix_condition_6.WeierstrassPolynomials_1.Z.polynomial_vanishing_condition_6 := by
  intro _ l Λ F D n p J Γ p1 m u exists_weighted_homogeneous_monic_relation h_mem_1419 hΓ hgen γ hγ
  apply le_antisymm
  · rw [Ideal.span_le]
    rintro _ ⟨b, ⟨κ, z, hκ, hz, rfl⟩, rfl⟩
    exact (WeierstrassEquation_1.period_pair_degree_bound Λ F D n p J Γ p1 u exists_weighted_homogeneous_monic_relation h_mem_1419 hΓ hgen γ hγ z hz).1 κ hκ
  · rw [residue_matrix_condition_6.WeierstrassPolynomials_1.Z.translated_series_ideal, Ideal.span_le]
    rintro _ ⟨z, b, hz, hb, rfl⟩
    exact (WeierstrassEquation_1.period_pair_degree_bound Λ F D n p J Γ p1 u exists_weighted_homogeneous_monic_relation h_mem_1419 hΓ hgen γ hγ z hz).2 b hb

end residue_matrix_condition_6.WeierstrassPolynomials_1
