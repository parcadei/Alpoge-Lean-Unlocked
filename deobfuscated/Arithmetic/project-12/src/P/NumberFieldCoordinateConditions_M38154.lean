import P.EtaleSolutionProductRatio_M67850

noncomputable section

namespace w_arith.PolyValuations

open Classical

namespace primitive_recursive_of_valuation

open Polynomial

abbrev matrices_over_subring (p : ℕ) [Fact p.Prime] := PadicAlgCl p

abbrev assemble_coefficient_data (p : ℕ) [Fact p.Prime] := RatFunc (PadicAlgCl p)

def mk (x : ℝ) (k : ℤ) : Γ := ((Multiplicative.ofAdd (toLex (x, k)) : Multiplicative (ℝ ×ₗ ℤ)) : Γ)

def ex {p : ℕ} [Fact p.Prime] (a : matrices_over_subring p) (P : (matrices_over_subring p)[X]) : (matrices_over_subring p)[X] := P.comp (X + C a)

def exists_uniform_exponent_for_matrix_coefficients {p : ℕ} [Fact p.Prime] (a : matrices_over_subring p) (t : Bool) (s : ℝ) (k : ℤ) (P : (matrices_over_subring p)[X]) : Γ :=
  (ex a P).support.sup fun n =>
    mk ((if t then Real.log ‖(ex a P).coeff n‖ else 0) + (n : ℝ) * s) (k * (n : ℤ))

theorem mk_mul_mk_eq_mk_add (x y : ℝ) (k j : ℤ) : mk x k * mk y j = mk (x + y) (k + j) := rfl

theorem mk_zero_zero_eq_one : mk 0 0 = 1 := rfl

theorem mk_pow_2 (x : ℝ) (k : ℤ) (n : ℕ) : mk x k ^ n = mk (n * x) (n * k) := by
  induction n with
  | zero => simpa using mk_zero_zero_eq_one.symm
  | succ n ih =>
    rw [pow_succ, ih, mk_mul_mk_eq_mk_add]
    congr 1 <;> push_cast <;> ring

theorem mk_ne_zero_2 (x : ℝ) (k : ℤ) : mk x k ≠ 0 := WithZero.coe_ne_zero

theorem mk_le_mk_right {x y : ℝ} (h : x ≤ y) (k : ℤ) : mk x k ≤ mk y k := by
  unfold mk
  rw [WithZero.coe_le_coe, Multiplicative.ofAdd_le]
  exact Prod.Lex.toLex_le_toLex'.2 ⟨h, fun _ => le_rfl⟩

theorem mul_lt_mul_of_right_ne_zero {Γ₀ : Type} [LinearOrderedCommGroupWithZero Γ₀]
    {a b c d : Γ₀} (h1 : a < b) (h2 : c ≤ d) (hd : d ≠ 0) :
    a * c < b * d :=
  (mul_le_mul' le_rfl h2).trans_lt (mul_lt_mul_of_pos_right h1 (zero_lt_iff.2 hd))

theorem exists_log_norm_valuation (p : ℕ) [Fact p.Prime] : ∃ φ : Valuation (matrices_over_subring p) Γ,
    ∀ c, φ c = if c = 0 then 0 else mk (Real.log ‖c‖) 0 := by
  refine ⟨
    { toFun := fun c => if c = 0 then 0 else mk (Real.log ‖c‖) 0
      map_zero' := by simp
      map_one' := by simpa using mk_zero_zero_eq_one
      map_mul' := fun x y => by
        by_cases hx : x = 0
        · simp [hx]
        by_cases hy : y = 0
        · simp [hy]
        simp only [mul_eq_zero, hx, hy, or_self, ite_false, mk_mul_mk_eq_mk_add, add_zero, norm_mul]
        rw [Real.log_mul (norm_ne_zero_iff.2 hx) (norm_ne_zero_iff.2 hy)]
      map_add_le_max' := fun x y => by
        by_cases hxy : x + y = 0
        · simp [hxy]
        by_cases hx : x = 0
        · simp [hx]
        by_cases hy : y = 0
        · simp [hy]
        simp only [hxy, hx, hy, ite_false]
        have hl : Real.log ‖x + y‖ ≤ max (Real.log ‖x‖) (Real.log ‖y‖) := by
          rcases le_total ‖x‖ ‖y‖ with h | h
          · exact (Real.log_le_log (norm_pos_iff.2 hxy) ((PadicAlgCl.isNonarchimedean p x y).trans
              (max_le h le_rfl))).trans (le_max_right _ _)
          · exact (Real.log_le_log (norm_pos_iff.2 hxy) ((PadicAlgCl.isNonarchimedean p x y).trans
              (max_le le_rfl h))).trans (le_max_left _ _)
        rcases le_total (Real.log ‖x‖) (Real.log ‖y‖) with h | h
        · rw [max_eq_right h] at hl
          exact (mk_le_mk_right hl 0).trans (le_max_right _ _)
        · rw [max_eq_left h] at hl
          exact (mk_le_mk_right hl 0).trans (le_max_left _ _) }, fun _ => rfl⟩

theorem exists_conditional_norm_valuation (p : ℕ) [Fact p.Prime] (t : Bool) : ∃ φ : Valuation (matrices_over_subring p) Γ,
    ∀ c, c ≠ 0 → φ c = mk (if t then Real.log ‖c‖ else 0) 0 := by
  cases t
  · exact ⟨1, fun c hc => by simp [Valuation.one_apply_of_ne_zero hc, mk_zero_zero_eq_one]⟩
  · obtain ⟨φ, hφ⟩ := exists_log_norm_valuation p
    exact ⟨φ, fun c hc => by simp [hφ, hc]⟩

def weighted_gauss_value {R Γ₀ : Type} [Field R] [LinearOrderedCommGroupWithZero Γ₀]
    (φ : Valuation R Γ₀) (g : Γ₀) (P : R[X]) : Γ₀ :=
  P.support.sup fun n => φ (P.coeff n) * g ^ n

theorem weighted_coeff_le_gauss_value {R Γ₀ : Type} [Field R] [LinearOrderedCommGroupWithZero Γ₀]
    (φ : Valuation R Γ₀) (g : Γ₀) (P : R[X]) (n : ℕ) :
    φ (P.coeff n) * g ^ n ≤ weighted_gauss_value φ g P := by
  by_cases hn : n ∈ P.support
  · exact Finset.le_sup (f := fun n => φ (P.coeff n) * g ^ n) hn
  · rw [Polynomial.notMem_support_iff.1 hn, φ.map_zero, zero_mul]
    exact zero_le

theorem weighted_gauss_value_ne_zero {R Γ₀ : Type} [Field R] [LinearOrderedCommGroupWithZero Γ₀]
    (φ : Valuation R Γ₀) {g : Γ₀} (hg : g ≠ 0)
    {P : R[X]} (hP : P ≠ 0) : weighted_gauss_value φ g P ≠ 0 := by
  intro h
  have h1 := weighted_coeff_le_gauss_value φ g P P.natDegree
  rw [h, le_zero_iff, mul_eq_zero] at h1
  rcases h1 with h1 | h1
  · exact Polynomial.leadingCoeff_ne_zero.2 hP ((Valuation.zero_iff φ).1 h1)
  · exact pow_ne_zero _ hg h1

theorem weighted_gauss_value_zero {R Γ₀ : Type} [Field R] [LinearOrderedCommGroupWithZero Γ₀]
    (φ : Valuation R Γ₀) (g : Γ₀) :
    weighted_gauss_value φ g 0 = 0 := by
  simp only [weighted_gauss_value, Polynomial.support_zero, Finset.sup_empty]
  exact le_antisymm bot_le zero_le

theorem exists_first_gauss_max {R Γ₀ : Type} [Field R] [LinearOrderedCommGroupWithZero Γ₀]
    (φ : Valuation R Γ₀) {g : Γ₀} (hg : g ≠ 0)
    (P : R[X]) (hP : P ≠ 0) : ∃ n, φ (P.coeff n) * g ^ n = weighted_gauss_value φ g P ∧
      ∀ m < n, φ (P.coeff m) * g ^ m < weighted_gauss_value φ g P := by
  obtain ⟨n0, form_nonneg_of_mem, he⟩ := Finset.exists_mem_eq_sup P.support
    (Polynomial.support_nonempty.2 hP) fun n => φ (P.coeff n) * g ^ n
  let S := P.support.filter fun n => φ (P.coeff n) * g ^ n = weighted_gauss_value φ g P
  have hS : S.Nonempty := ⟨n0, Finset.mem_filter.2 ⟨form_nonneg_of_mem, he.symm⟩⟩
  refine ⟨S.min' hS, (Finset.mem_filter.1 (S.min'_mem hS)).2, fun m hm => ?_⟩
  refine lt_of_le_of_ne (weighted_coeff_le_gauss_value φ g P m) fun h => ?_
  have hm0 : m ∈ P.support := by
    rw [Polynomial.mem_support_iff]
    intro h0
    rw [h0, φ.map_zero, zero_mul] at h
    exact weighted_gauss_value_ne_zero φ hg hP h.symm
  exact absurd (S.min'_le m (Finset.mem_filter.2 ⟨hm0, h⟩)) (not_le.2 hm)

theorem weighted_gauss_add_le_max {R Γ₀ : Type} [Field R] [LinearOrderedCommGroupWithZero Γ₀]
    (φ : Valuation R Γ₀) (g : Γ₀) (P Q : R[X]) :
    weighted_gauss_value φ g (P + Q) ≤ max (weighted_gauss_value φ g P) (weighted_gauss_value φ g Q) := by
  refine Finset.sup_le fun n _ => ?_
  rw [Polynomial.coeff_add]
  refine (mul_le_mul' (φ.map_add _ _) le_rfl).trans ?_
  rcases le_total (φ (P.coeff n)) (φ (Q.coeff n)) with h | h
  · rw [max_eq_right h]
    exact (weighted_coeff_le_gauss_value φ g Q n).trans (le_max_right _ _)
  · rw [max_eq_left h]
    exact (weighted_coeff_le_gauss_value φ g P n).trans (le_max_left _ _)

theorem weighted_gauss_mul_le {R Γ₀ : Type} [Field R] [LinearOrderedCommGroupWithZero Γ₀]
    (φ : Valuation R Γ₀) {g : Γ₀} (hg : g ≠ 0)
    (P Q : R[X]) :
    weighted_gauss_value φ g (P * Q) ≤ weighted_gauss_value φ g P * weighted_gauss_value φ g Q := by
  refine Finset.sup_le fun n _ => ?_
  have hgn : 0 < g ^ n := zero_lt_iff.2 (pow_ne_zero _ hg)
  rw [← le_mul_inv_iff₀ hgn, Polynomial.coeff_mul]
  refine φ.map_sum_le fun x hx => ?_
  rw [le_mul_inv_iff₀ hgn, φ.map_mul, ← Finset.HasAntidiagonal.mem_antidiagonal.1 hx, pow_add,
    mul_mul_mul_comm]
  exact mul_le_mul' (weighted_coeff_le_gauss_value φ g P x.1) (weighted_coeff_le_gauss_value φ g Q x.2)

theorem weighted_gauss_mul {R Γ₀ : Type} [Field R] [LinearOrderedCommGroupWithZero Γ₀]
    (φ : Valuation R Γ₀) {g : Γ₀} (hg : g ≠ 0)
    (P Q : R[X]) :
    weighted_gauss_value φ g (P * Q) = weighted_gauss_value φ g P * weighted_gauss_value φ g Q := by
  by_cases hP : P = 0
  · simp [hP, weighted_gauss_value_zero]
  by_cases hQ : Q = 0
  · simp [hQ, weighted_gauss_value_zero]
  refine le_antisymm (weighted_gauss_mul_le φ hg P Q) ?_
  obtain ⟨i, hi, hi'⟩ := exists_first_gauss_max φ hg P hP
  obtain ⟨j, hj, hj'⟩ := exists_first_gauss_max φ hg Q hQ
  have hA := weighted_gauss_value_ne_zero φ hg hP
  have hB := weighted_gauss_value_ne_zero φ hg hQ
  have hgn : 0 < g ^ (i + j) := zero_lt_iff.2 (pow_ne_zero _ hg)
  have height_bound_prod : ∀ x y : ℕ, φ (P.coeff x * Q.coeff y) * g ^ (x + y) =
      (φ (P.coeff x) * g ^ x) * (φ (Q.coeff y) * g ^ y) := fun x y => by
    rw [φ.map_mul, pow_add, mul_mul_mul_comm]
  have key : φ ((P * Q).coeff (i + j)) = φ (P.coeff i * Q.coeff j) := by
    rw [Polynomial.coeff_mul]
    refine φ.map_sum_eq_of_lt (f := fun x => P.coeff x.1 * Q.coeff x.2) (j := (i, j))
      (Finset.HasAntidiagonal.mem_antidiagonal.2 rfl) fun x hx => ?_
    obtain ⟨hx1, hx2⟩ := Finset.mem_sdiff.1 hx
    have hs := Finset.HasAntidiagonal.mem_antidiagonal.1 hx1
    refine lt_of_mul_lt_mul_right ?_ (zero_le (a := g ^ (i + j)))
    show φ (P.coeff x.1 * Q.coeff x.2) * g ^ (i + j) < φ (P.coeff i * Q.coeff j) * g ^ (i + j)
    rw [← hs, height_bound_prod, hs, height_bound_prod, hi, hj]
    rcases lt_trichotomy x.1 i with h | h | h
    · exact mul_lt_mul_of_right_ne_zero (hi' _ h) (weighted_coeff_le_gauss_value φ g Q _) hB
    · exfalso
      refine hx2 (Finset.mem_singleton.2 (Prod.ext h ?_))
      simp only
      omega
    · rw [mul_comm, mul_comm (weighted_gauss_value φ g P)]
      exact mul_lt_mul_of_right_ne_zero (hj' _ (by omega)) (weighted_coeff_le_gauss_value φ g P _) hA
  calc weighted_gauss_value φ g P * weighted_gauss_value φ g Q
      = φ ((P * Q).coeff (i + j)) * g ^ (i + j) := by rw [key, height_bound_prod, hi, hj]
    _ ≤ weighted_gauss_value φ g (P * Q) := weighted_coeff_le_gauss_value φ g _ _

def weighted_gauss_valuation_1 {R Γ₀ : Type} [Field R] [LinearOrderedCommGroupWithZero Γ₀]
    (φ : Valuation R Γ₀) {g : Γ₀} (hg : g ≠ 0) :
    Valuation R[X] Γ₀ where
  toFun := weighted_gauss_value φ g
  map_zero' := weighted_gauss_value_zero φ g
  map_one' := by
    show weighted_gauss_value φ g 1 = 1
    rw [weighted_gauss_value, ← Polynomial.C_1, Polynomial.support_C one_ne_zero, Finset.sup_singleton]
    simp
  map_mul' := weighted_gauss_mul φ hg
  map_add_le_max' := weighted_gauss_add_le_max φ g

theorem local_value_eq_weighted_gauss (p : ℕ) [Fact p.Prime] (a : matrices_over_subring p) (t : Bool) (s : ℝ) (k : ℤ)
    (φ : Valuation (matrices_over_subring p) Γ) (hφ : ∀ c, c ≠ 0 → φ c = mk (if t then Real.log ‖c‖ else 0) 0)
    (P : (matrices_over_subring p)[X]) : exists_uniform_exponent_for_matrix_coefficients a t s k P = weighted_gauss_value φ (mk s k) (ex a P) := by
  unfold exists_uniform_exponent_for_matrix_coefficients weighted_gauss_value
  refine Finset.sup_congr rfl fun n hn => ?_
  rw [hφ _ (Polynomial.mem_support_iff.1 hn), mk_pow_2,
    mk_mul_mk_eq_mk_add]
  congr 1
  ring

theorem expansion_ne_zero {p : ℕ} [Fact p.Prime] (a : matrices_over_subring p) {P : (matrices_over_subring p)[X]} (hP : P ≠ 0) :
    ex a P ≠ 0 := by
  intro h
  apply hP
  have h2 : (ex a P).comp (X - C a) = P := by
    simp [ex, Polynomial.comp_assoc]
  rw [← h2, h, Polynomial.zero_comp]

theorem coefficient_specialization_eq (p : ℕ) [Fact p.Prime] (a : matrices_over_subring p) (t : Bool) (s : ℝ) (k : ℤ) :
    ∃ v : Valuation (assemble_coefficient_data p) Γ, ∀ P : (matrices_over_subring p)[X],
      v (algebraMap (matrices_over_subring p)[X] (assemble_coefficient_data p) P) = exists_uniform_exponent_for_matrix_coefficients a t s k P := by
  obtain ⟨φ, hφ⟩ := exists_conditional_norm_valuation p t
  let V : Valuation (matrices_over_subring p)[X] Γ :=
    (weighted_gauss_valuation_1 φ (mk_ne_zero_2 s k)).comap (Polynomial.compRingHom (X + C a))
  have hS : nonZeroDivisors (matrices_over_subring p)[X] ≤ V.supp.primeCompl := by
    intro P hP hsupp
    rw [SetLike.mem_coe, Valuation.mem_supp_iff] at hsupp
    exact weighted_gauss_value_ne_zero _ (mk_ne_zero_2 s k)
      (expansion_ne_zero a (nonZeroDivisors.ne_zero hP)) hsupp
  refine ⟨V.extendToLocalization hS (assemble_coefficient_data p), fun P => ?_⟩
  rw [Valuation.extendToLocalization_apply_map_apply, local_value_eq_weighted_gauss p a t s k φ hφ]
  rfl

def aeval_preserves_congruence {p : ℕ} [Fact p.Prime] (a : matrices_over_subring p) (t : Bool) (s : ℝ) (k : ℤ) : Valuation (assemble_coefficient_data p) Γ :=
  Classical.choose (coefficient_specialization_eq p a t s k)

theorem ratfunc_derivation_polynomial (K : Type*) [Field K] :
    ∃ D : Derivation K (RatFunc K) (RatFunc K), D RatFunc.X = 1 ∧
      ∀ P : K[X], D (algebraMap K[X] (RatFunc K) P) =
        algebraMap K[X] (RatFunc K) (derivative P) := by
  let F := RatFunc K
  let i : K[X] →+* F := algebraMap K[X] F
  let g : K[X] →+* TrivSqZeroExt F F :=
    { toFun := fun P => TrivSqZeroExt.inl (i P) + TrivSqZeroExt.inr (i (derivative P))
      map_one' := by ext <;> simp
      map_mul' := by
        intro P Q
        ext
        · simp
          ring
        · simp [derivative_mul, smul_eq_mul]
          ring
      map_zero' := by ext <;> simp
      map_add' := by intro P Q; ext <;> simp <;> ring }
  have hgf : ∀ P, (g P).fst = i P := fun P => by simp [g]
  have hgs : ∀ P, (g P).snd = i (derivative P) := fun P => by simp [g]
  have hg : ∀ y : nonZeroDivisors K[X], IsUnit (g y) := by
    intro y
    rw [TrivSqZeroExt.isUnit_iff_isUnit_fst]
    have : (y : K[X]) ≠ 0 := nonZeroDivisors.ne_zero y.2
    rw [hgf]
    have h2 := (IsFractionRing.injective K[X] F).ne this
    rw [map_zero] at h2
    exact isUnit_iff_ne_zero.mpr h2
  let L : F →+* TrivSqZeroExt F F := IsLocalization.lift (M := nonZeroDivisors K[X]) hg
  have h_loc_11844 : ∀ P : K[X], L (i P) = g P := fun P => IsLocalization.lift_eq hg P
  have hfst : ∀ x : F, (L x).fst = x := by
    have h : ((TrivSqZeroExt.fstHom F F F).toRingHom).comp L = RingHom.id F := by
      apply IsLocalization.ringHom_ext (nonZeroDivisors K[X])
      refine RingHom.ext fun P => ?_
      simp only [RingHom.comp_apply, RingHom.id_apply]
      rw [h_loc_11844 P]
      exact hgf P
    intro x
    exact congrArg (fun f : F →+* F => f x) h
  have hC : ∀ c : K, (L (algebraMap K F c)).snd = 0 := by
    intro c
    have : algebraMap K F c = i (Polynomial.C c) := (RatFunc.algebraMap_C c).symm
    rw [this, h_loc_11844, hgs]
    simp
  let BoundedTranscendenceData : F →ₗ[K] F :=
    { toFun := fun x => (L x).snd
      map_add' := by intro x y; simp
      map_smul' := by
        intro c x
        simp only [RingHom.id_apply, Algebra.smul_def, map_mul, TrivSqZeroExt.snd_mul, hfst, hC]
        simp }
  refine ⟨Derivation.mk' BoundedTranscendenceData ?_, ?_, ?_⟩
  · intro a b
    show (L (a * b)).snd = a • (L b).snd + b • (L a).snd
    rw [map_mul, TrivSqZeroExt.snd_mul, hfst, hfst]
    simp [smul_eq_mul]
    ring
  · show (L RatFunc.X).snd = 1
    rw [← RatFunc.algebraMap_X]
    show (L (i Polynomial.X)).snd = 1
    rw [h_loc_11844, hgs]
    simp [i]
  · intro P
    show (L (i P)).snd = i (derivative P)
    rw [h_loc_11844, hgs]

theorem derivative_algebra_map (p : ℕ) [Fact p.Prime] :
    ∃ D : Derivation (matrices_over_subring p) (assemble_coefficient_data p) (assemble_coefficient_data p), D RatFunc.X = 1 ∧
      ∀ P : (matrices_over_subring p)[X], D (algebraMap (matrices_over_subring p)[X] (assemble_coefficient_data p) P) = algebraMap (matrices_over_subring p)[X] (assemble_coefficient_data p) (derivative P) := by
  exact ratfunc_derivation_polynomial (matrices_over_subring p)

def padic_field_derivation (p : ℕ) [Fact p.Prime] : Derivation (matrices_over_subring p) (assemble_coefficient_data p) (assemble_coefficient_data p) := Classical.choose (derivative_algebra_map p)

def is_continuous_matrix_operator (p : ℕ) [Fact p.Prime] (l : matrices_over_subring p → matrices_over_subring p) : Prop :=
  (∀ a b, a ≠ 0 → b ≠ 0 → ‖l (a * b) - l a - l b‖ ≤ ‖(p : matrices_over_subring p)‖) ∧
  (∀ a b, ‖(a + b) * l (a + b) - a * l a - b * l b‖ ≤ ‖(p : matrices_over_subring p)‖ * max ‖a‖ ‖b‖) ∧
  ‖l p - 1‖ ≤ ‖(p : matrices_over_subring p)‖

def transform_local_polynomial {p : ℕ} [Fact p.Prime] (l : matrices_over_subring p → matrices_over_subring p) (b : matrices_over_subring p) (P : (matrices_over_subring p)[X]) : (matrices_over_subring p)[X] :=
  ((ex b P).sum fun n c => C (c * l c) * X ^ n).comp (X - C b)

def det_linear_evaluations_eq_det_mul_det {p : ℕ} [Fact p.Prime] (l : matrices_over_subring p → matrices_over_subring p) (b : matrices_over_subring p) (g : assemble_coefficient_data p) : assemble_coefficient_data p :=
  (algebraMap (matrices_over_subring p)[X] (assemble_coefficient_data p) g.denom * algebraMap (matrices_over_subring p)[X] (assemble_coefficient_data p) (transform_local_polynomial l b g.num) -
    algebraMap (matrices_over_subring p)[X] (assemble_coefficient_data p) g.num * algebraMap (matrices_over_subring p)[X] (assemble_coefficient_data p) (transform_local_polynomial l b g.denom)) /
    algebraMap (matrices_over_subring p)[X] (assemble_coefficient_data p) g.denom ^ 2

theorem norm_add_le_max_2 {p : ℕ} [Fact p.Prime] (x y : matrices_over_subring p) : ‖x + y‖ ≤ max ‖x‖ ‖y‖ :=
  PadicAlgCl.isNonarchimedean p x y

theorem norm_sum_le_1 {p : ℕ} [Fact p.Prime] {ι : Type*} (s : Finset ι) (f : ι → matrices_over_subring p)
    (r : ℝ) (hr : 0 ≤ r) (h : ∀ i ∈ s, ‖f i‖ ≤ r) : ‖∑ i ∈ s, f i‖ ≤ r := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hr
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    refine (norm_add_le_max_2 _ _).trans (max_le (h a (by simp)) (ih fun i hi => h i (by simp [hi])))

theorem expansion_add {p : ℕ} [Fact p.Prime] (b : matrices_over_subring p) (A B : (matrices_over_subring p)[X]) :
    ex b (A + B) = ex b A + ex b B := by simp [ex, add_comp]

theorem expand_sub {p : ℕ} [Fact p.Prime] (b : matrices_over_subring p) (A B : (matrices_over_subring p)[X]) :
    ex b (A - B) = ex b A - ex b B := by simp [ex, sub_comp]

theorem expansion_mul_1 {p : ℕ} [Fact p.Prime] (b : matrices_over_subring p) (A B : (matrices_over_subring p)[X]) :
    ex b (A * B) = ex b A * ex b B := by simp [ex, mul_comp]

theorem coeff_expand_transform {p : ℕ} [Fact p.Prime] (l : matrices_over_subring p → matrices_over_subring p) (b : matrices_over_subring p)
    (P : (matrices_over_subring p)[X]) (n : ℕ) :
    (ex b (transform_local_polynomial l b P)).coeff n = (ex b P).coeff n * l ((ex b P).coeff n) := by
  have h1 : ex b (transform_local_polynomial l b P) = (ex b P).sum fun n c => C (c * l c) * X ^ n := by
    simp only [ex, transform_local_polynomial, comp_assoc]
    simp
  rw [h1, Polynomial.sum_def, Polynomial.finsetSum_coeff]
  simp only [coeff_C_mul_X_pow]
  rw [Finset.sum_ite_eq]
  split_ifs with h
  · rfl
  · rw [Polynomial.notMem_support_iff.mp h]; simp

theorem transform_constant {p : ℕ} [Fact p.Prime] (l : matrices_over_subring p → matrices_over_subring p) (b c : matrices_over_subring p) :
    transform_local_polynomial l b (C c) = C (c * l c) := by
  simp only [transform_local_polynomial, ex, C_comp]
  rw [Polynomial.sum_C_index (by simp)]
  simp

theorem mk_mono_left {x y : ℝ} (k : ℤ) (h : x ≤ y) : mk x k ≤ mk y k := by
  unfold mk
  rw [WithZero.coe_le_coe, Multiplicative.ofAdd_le, Prod.Lex.toLex_le_toLex]
  rcases h.lt_or_eq with h | h
  · exact Or.inl h
  · exact Or.inr ⟨h, le_rfl⟩

theorem mk_mul_mk_3 (x y : ℝ) (k j : ℤ) : mk x k * mk y j = mk (x + y) (k + j) := by
  unfold mk
  rw [← WithZero.coe_mul, ← ofAdd_add]
  rfl

theorem gauss_value_constant {p : ℕ} [Fact p.Prime] (b c : matrices_over_subring p) (s : ℝ) (k : ℤ) (hc : c ≠ 0) :
    exists_uniform_exponent_for_matrix_coefficients b true s k (C c) = mk (Real.log ‖c‖) 0 := by
  simp [exists_uniform_exponent_for_matrix_coefficients, ex, C_comp, Polynomial.support_C hc]

theorem weighted_term_le_gauss {p : ℕ} [Fact p.Prime] (b : matrices_over_subring p) (s : ℝ) (k : ℤ) (P : (matrices_over_subring p)[X])
    (n : ℕ) (hn : (ex b P).coeff n ≠ 0) :
    mk (Real.log ‖(ex b P).coeff n‖ + (n : ℝ) * s) (k * (n : ℤ)) ≤ exists_uniform_exponent_for_matrix_coefficients b true s k P := by
  unfold exists_uniform_exponent_for_matrix_coefficients
  exact Finset.le_sup (f := fun n =>
    mk ((if true then Real.log ‖(ex b P).coeff n‖ else 0) + (n : ℝ) * s) (k * (n : ℤ)))
    (Polynomial.mem_support_iff.mpr hn)

theorem gauss_value_le_of_coeff_le {p : ℕ} [Fact p.Prime] (b : matrices_over_subring p) (s : ℝ) (k : ℤ) (P : (matrices_over_subring p)[X])
    (T : Γ) (h : ∀ n, (ex b P).coeff n ≠ 0 →
      mk (Real.log ‖(ex b P).coeff n‖ + (n : ℝ) * s) (k * (n : ℤ)) ≤ T) :
    exists_uniform_exponent_for_matrix_coefficients b true s k P ≤ T := by
  unfold exists_uniform_exponent_for_matrix_coefficients
  refine Finset.sup_le fun n hn => ?_
  simpa using h n (Polynomial.mem_support_iff.mp hn)

theorem weighted_error_le_prime_mul {p : ℕ} [Fact p.Prime] (s : ℝ) (k : ℤ) (n : ℕ) (e a : matrices_over_subring p)
    (he : e ≠ 0) (ha : a ≠ 0) (h : ‖e‖ ≤ ‖(p : matrices_over_subring p)‖ * ‖a‖) :
    mk (Real.log ‖e‖ + (n : ℝ) * s) (k * (n : ℤ)) ≤
      mk (Real.log ‖(p : matrices_over_subring p)‖) 0 * mk (Real.log ‖a‖ + (n : ℝ) * s) (k * (n : ℤ)) := by
  have hp : (p : matrices_over_subring p) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  rw [mk_mul_mk_3, zero_add]
  apply mk_mono_left
  have := Real.log_le_log (norm_pos_iff.mpr he) h
  rw [Real.log_mul (norm_ne_zero_iff.mpr hp) (norm_ne_zero_iff.mpr ha)] at this
  linarith

theorem ne_zero_of_norm_domination {p : ℕ} [Fact p.Prime] {e a : matrices_over_subring p} {c : ℝ} (he : e ≠ 0)
    (h : ‖e‖ ≤ c * ‖a‖) : a ≠ 0 := by
  rintro rfl
  rw [norm_zero, mul_zero] at h
  exact he (norm_le_zero_iff.mp h)

theorem norm_sum_log_error {p : ℕ} [Fact p.Prime] (l : matrices_over_subring p → matrices_over_subring p) (hl : is_continuous_matrix_operator p l) {ι : Type*}
    (s : Finset ι) (f : ι → matrices_over_subring p) (r : ℝ) (hr : 0 ≤ r) (h : ∀ i ∈ s, ‖f i‖ ≤ r) :
    ‖(∑ i ∈ s, f i) * l (∑ i ∈ s, f i) - ∑ i ∈ s, f i * l (f i)‖ ≤ ‖(p : matrices_over_subring p)‖ * r := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using mul_nonneg (norm_nonneg _) hr
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    have h1 := hl.2.1 (f a) (∑ i ∈ s, f i)
    have h2 := ih fun i hi => h i (by simp [hi])
    have h3 : ‖∑ i ∈ s, f i‖ ≤ r := norm_sum_le_1 s f r hr fun i hi => h i (by simp [hi])
    have h4 : ‖f a‖ ≤ r := h a (by simp)
    have e : (f a + ∑ i ∈ s, f i) * l (f a + ∑ i ∈ s, f i) -
        (f a * l (f a) + ∑ i ∈ s, f i * l (f i)) =
        ((f a + ∑ i ∈ s, f i) * l (f a + ∑ i ∈ s, f i) - f a * l (f a) -
          (∑ i ∈ s, f i) * l (∑ i ∈ s, f i)) +
        ((∑ i ∈ s, f i) * l (∑ i ∈ s, f i) - ∑ i ∈ s, f i * l (f i)) := by ring
    rw [e]
    refine (norm_add_le_max_2 _ _).trans (max_le (h1.trans ?_) h2)
    exact mul_le_mul_of_nonneg_left (max_le h4 h3) (norm_nonneg _)

theorem local_transform_add_error {p : ℕ} [Fact p.Prime] (l : matrices_over_subring p → matrices_over_subring p) (hl : is_continuous_matrix_operator p l) (b : matrices_over_subring p)
    (s : ℝ) (k : ℤ) (A B : (matrices_over_subring p)[X]) :
    exists_uniform_exponent_for_matrix_coefficients b true s k (transform_local_polynomial l b (A + B) - transform_local_polynomial l b A - transform_local_polynomial l b B) ≤
      mk (Real.log ‖(p : matrices_over_subring p)‖) 0 * max (exists_uniform_exponent_for_matrix_coefficients b true s k A) (exists_uniform_exponent_for_matrix_coefficients b true s k B) := by
  refine gauss_value_le_of_coeff_le b s k _ _ fun n hn => ?_
  have hc : (ex b (transform_local_polynomial l b (A + B) - transform_local_polynomial l b A - transform_local_polynomial l b B)).coeff n =
      ((ex b A).coeff n + (ex b B).coeff n) * l ((ex b A).coeff n + (ex b B).coeff n) -
        (ex b A).coeff n * l ((ex b A).coeff n) - (ex b B).coeff n * l ((ex b B).coeff n) := by
    simp only [expand_sub, coeff_sub, coeff_expand_transform, expansion_add, coeff_add]
  rw [hc] at hn ⊢
  have hb := hl.2.1 ((ex b A).coeff n) ((ex b B).coeff n)
  rcases le_total ‖(ex b A).coeff n‖ ‖(ex b B).coeff n‖ with h | h
  · rw [max_eq_right h] at hb
    have hB : (ex b B).coeff n ≠ 0 := ne_zero_of_norm_domination hn hb
    refine (weighted_error_le_prime_mul s k n _ _ hn hB hb).trans ?_
    exact mul_le_mul_right ((weighted_term_le_gauss b s k B n hB).trans (le_max_right _ _)) _
  · rw [max_eq_left h] at hb
    have hA : (ex b A).coeff n ≠ 0 := ne_zero_of_norm_domination hn hb
    refine (weighted_error_le_prime_mul s k n _ _ hn hA hb).trans ?_
    exact mul_le_mul_right ((weighted_term_le_gauss b s k A n hA).trans (le_max_left _ _)) _

theorem convolution_log_error_bound {p : ℕ} [Fact p.Prime] (l : matrices_over_subring p → matrices_over_subring p) (hl : is_continuous_matrix_operator p l)
    (a h : ℕ → matrices_over_subring p) (n : ℕ) :
    ∃ x ∈ Finset.HasAntidiagonal.antidiagonal n,
      ‖(∑ y ∈ Finset.HasAntidiagonal.antidiagonal n, a y.1 * h y.2) *
          l (∑ y ∈ Finset.HasAntidiagonal.antidiagonal n, a y.1 * h y.2)
        - ∑ y ∈ Finset.HasAntidiagonal.antidiagonal n, a y.1 * (h y.2 * l (h y.2))
        - ∑ y ∈ Finset.HasAntidiagonal.antidiagonal n, a y.1 * l (a y.1) * h y.2‖ ≤
        ‖(p : matrices_over_subring p)‖ * ‖a x.1 * h x.2‖ := by
  obtain ⟨x, hx, hmax⟩ := Finset.exists_max_image (Finset.HasAntidiagonal.antidiagonal n)
    (fun y => ‖a y.1 * h y.2‖) ⟨(0, n), by simp⟩
  refine ⟨x, hx, ?_⟩
  set S := Finset.HasAntidiagonal.antidiagonal n
  have e : (∑ y ∈ S, a y.1 * h y.2) * l (∑ y ∈ S, a y.1 * h y.2)
        - ∑ y ∈ S, a y.1 * (h y.2 * l (h y.2)) - ∑ y ∈ S, a y.1 * l (a y.1) * h y.2 =
      ((∑ y ∈ S, a y.1 * h y.2) * l (∑ y ∈ S, a y.1 * h y.2) -
        ∑ y ∈ S, a y.1 * h y.2 * l (a y.1 * h y.2)) +
      ∑ y ∈ S, a y.1 * h y.2 * (l (a y.1 * h y.2) - l (a y.1) - l (h y.2)) := by
    simp only [mul_sub, Finset.sum_sub_distrib]
    have e1 : ∀ y ∈ S, a y.1 * (h y.2 * l (h y.2)) = a y.1 * h y.2 * l (h y.2) := fun _ _ => by ring
    have e2 : ∀ y ∈ S, a y.1 * l (a y.1) * h y.2 = a y.1 * h y.2 * l (a y.1) := fun _ _ => by ring
    rw [Finset.sum_congr rfl e1, Finset.sum_congr rfl e2]
    ring
  rw [e]
  have hr : 0 ≤ ‖a x.1 * h x.2‖ := norm_nonneg _
  refine (norm_add_le_max_2 _ _).trans (max_le ?_ ?_)
  · exact norm_sum_log_error l hl S (fun y => a y.1 * h y.2) _ hr hmax
  · refine norm_sum_le_1 S _ _ (mul_nonneg (norm_nonneg _) hr) fun y hy => ?_
    by_cases h0 : a y.1 = 0
    · simp only [h0, zero_mul, norm_zero]; exact mul_nonneg (norm_nonneg _) hr
    by_cases h1 : h y.2 = 0
    · simp only [h1, mul_zero, zero_mul, norm_zero]; exact mul_nonneg (norm_nonneg _) hr
    rw [norm_mul, mul_comm]
    exact mul_le_mul (hl.1 _ _ h0 h1) (hmax y hy) (norm_nonneg _) (norm_nonneg _)

theorem transform_leibniz_error {p : ℕ} [Fact p.Prime] (l : matrices_over_subring p → matrices_over_subring p) (hl : is_continuous_matrix_operator p l) (b : matrices_over_subring p)
    (s : ℝ) (k : ℤ) (A H : (matrices_over_subring p)[X]) :
    exists_uniform_exponent_for_matrix_coefficients b true s k (transform_local_polynomial l b (A * H) - A * transform_local_polynomial l b H - transform_local_polynomial l b A * H) ≤
      mk (Real.log ‖(p : matrices_over_subring p)‖) 0 * (exists_uniform_exponent_for_matrix_coefficients b true s k A * exists_uniform_exponent_for_matrix_coefficients b true s k H) := by
  refine gauss_value_le_of_coeff_le b s k _ _ fun n hn => ?_
  have hc : (ex b (transform_local_polynomial l b (A * H) - A * transform_local_polynomial l b H - transform_local_polynomial l b A * H)).coeff n =
      (∑ y ∈ Finset.HasAntidiagonal.antidiagonal n, (ex b A).coeff y.1 * (ex b H).coeff y.2) *
        l (∑ y ∈ Finset.HasAntidiagonal.antidiagonal n, (ex b A).coeff y.1 * (ex b H).coeff y.2)
      - ∑ y ∈ Finset.HasAntidiagonal.antidiagonal n, (ex b A).coeff y.1 *
          ((ex b H).coeff y.2 * l ((ex b H).coeff y.2))
      - ∑ y ∈ Finset.HasAntidiagonal.antidiagonal n, (ex b A).coeff y.1 * l ((ex b A).coeff y.1) *
          (ex b H).coeff y.2 := by
    simp only [expand_sub, coeff_sub, coeff_expand_transform, expansion_mul_1, coeff_mul]
  rw [hc] at hn ⊢
  obtain ⟨x, hx, hb⟩ := convolution_log_error_bound l hl (fun i => (ex b A).coeff i)
    (fun i => (ex b H).coeff i) n
  have h_le_1613 : (ex b A).coeff x.1 * (ex b H).coeff x.2 ≠ 0 := ne_zero_of_norm_domination hn hb
  have hA : (ex b A).coeff x.1 ≠ 0 := left_ne_zero_of_mul h_le_1613
  have hH : (ex b H).coeff x.2 ≠ 0 := right_ne_zero_of_mul h_le_1613
  refine (weighted_error_le_prime_mul s k n _ _ hn h_le_1613 hb).trans ?_
  refine mul_le_mul_right ?_ _
  have hn' : x.1 + x.2 = n := Finset.HasAntidiagonal.mem_antidiagonal.mp hx
  have e : mk (Real.log ‖(ex b A).coeff x.1 * (ex b H).coeff x.2‖ + (n : ℝ) * s) (k * (n : ℤ)) =
      mk (Real.log ‖(ex b A).coeff x.1‖ + (x.1 : ℝ) * s) (k * (x.1 : ℤ)) *
        mk (Real.log ‖(ex b H).coeff x.2‖ + (x.2 : ℝ) * s) (k * (x.2 : ℤ)) := by
    rw [mk_mul_mk_3, norm_mul, Real.log_mul (norm_ne_zero_iff.mpr hA)
      (norm_ne_zero_iff.mpr hH), ← hn']
    push_cast
    congr 1 <;> ring
  rw [e]
  exact mul_le_mul' (weighted_term_le_gauss b s k A _ hA) (weighted_term_le_gauss b s k H _ hH)

def polynomial_coefficient_data {p : ℕ} [Fact p.Prime] (l : matrices_over_subring p → matrices_over_subring p) (b : matrices_over_subring p) (A B : (matrices_over_subring p)[X]) : assemble_coefficient_data p :=
  (algebraMap (matrices_over_subring p)[X] (assemble_coefficient_data p) B * algebraMap (matrices_over_subring p)[X] (assemble_coefficient_data p) (transform_local_polynomial l b A) -
    algebraMap (matrices_over_subring p)[X] (assemble_coefficient_data p) A * algebraMap (matrices_over_subring p)[X] (assemble_coefficient_data p) (transform_local_polynomial l b B)) /
    algebraMap (matrices_over_subring p)[X] (assemble_coefficient_data p) B ^ 2

theorem coordinate_derivative_num_denom {p : ℕ} [Fact p.Prime] (l : matrices_over_subring p → matrices_over_subring p) (b : matrices_over_subring p) (g : assemble_coefficient_data p) :
    det_linear_evaluations_eq_det_mul_det l b g = polynomial_coefficient_data l b g.num g.denom := rfl

theorem valuation_algebra_map_polynomial {p : ℕ} [Fact p.Prime] (b : matrices_over_subring p) (s : ℝ) (k : ℤ) (P : (matrices_over_subring p)[X]) :
    aeval_preserves_congruence b true s k (algebraMap (matrices_over_subring p)[X] (assemble_coefficient_data p) P) = exists_uniform_exponent_for_matrix_coefficients b true s k P :=
  Classical.choose_spec (coefficient_specialization_eq p b true s k) P

theorem valuation_prime_1 {p : ℕ} [Fact p.Prime] (b : matrices_over_subring p) (s : ℝ) (k : ℤ) :
    aeval_preserves_congruence b true s k (p : assemble_coefficient_data p) = mk (Real.log ‖(p : matrices_over_subring p)‖) 0 := by
  have hp : (p : matrices_over_subring p) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  have e : (p : assemble_coefficient_data p) = algebraMap (matrices_over_subring p)[X] (assemble_coefficient_data p) (C (p : matrices_over_subring p)) := by simp
  rw [e, valuation_algebra_map_polynomial, gauss_value_constant b _ s k hp]

theorem valuation_div_le_of_eq {F : Type*} [Field F] (v : Valuation F Γ) (c : Γ) (e t y z : F)
    (h : v e ≤ c * v t) (hz : t / y = z) : v (e / y) ≤ c * v z := by
  rw [← hz, map_div₀, map_div₀, div_eq_mul_inv, div_eq_mul_inv, ← mul_assoc]
  exact mul_le_mul_left h _


theorem quotient_difference_identity {F : Type*} [Field F] (x y h has_deriv_at_linear_exp_action exists_gl_of_dyadic_inverse is_homogeneous_det_1 h_arg_11582 h_arg_306 : F) (hy : y ≠ 0)
    (hh : h ≠ 0) :
    (y * h * h_arg_11582 - x * h * h_arg_306) / (y * h) ^ 2 - (y * has_deriv_at_linear_exp_action - x * exists_gl_of_dyadic_inverse) / y ^ 2 =
      (h_arg_11582 - x * is_homogeneous_det_1 - has_deriv_at_linear_exp_action * h) / (y * h) - x * (h_arg_306 - y * is_homogeneous_det_1 - exists_gl_of_dyadic_inverse * h) / (y * (y * h)) := by
  field_simp
  ring

theorem fraction_operator_cancel_common_factor {p : ℕ} [Fact p.Prime] (l : matrices_over_subring p → matrices_over_subring p) (hl : is_continuous_matrix_operator p l) (b : matrices_over_subring p) (s : ℝ)
    (k : ℤ) (X Y H : (matrices_over_subring p)[X]) (hY : Y ≠ 0) (hH : H ≠ 0) :
    aeval_preserves_congruence b true s k (polynomial_coefficient_data l b (X * H) (Y * H) - polynomial_coefficient_data l b X Y) ≤
      aeval_preserves_congruence b true s k (p : assemble_coefficient_data p) *
        aeval_preserves_congruence b true s k (algebraMap (matrices_over_subring p)[X] (assemble_coefficient_data p) X / algebraMap (matrices_over_subring p)[X] (assemble_coefficient_data p) Y) := by
  have hY' : algebraMap (matrices_over_subring p)[X] (assemble_coefficient_data p) Y ≠ 0 := by simpa using hY
  have h_le_7456 : algebraMap (matrices_over_subring p)[X] (assemble_coefficient_data p) H ≠ 0 := by simpa using hH
  have hm := transform_leibniz_error l hl b s k
  simp only [← valuation_algebra_map_polynomial, map_sub, map_mul] at hm
  unfold polynomial_coefficient_data
  rw [map_mul, map_mul, quotient_difference_identity _ _ _ _ _ _ _ _ hY' h_le_7456]
  refine Valuation.map_sub_le _ ?_ ?_
  · refine valuation_div_le_of_eq _ _ _ (algebraMap (matrices_over_subring p)[X] (assemble_coefficient_data p) X * algebraMap (matrices_over_subring p)[X] (assemble_coefficient_data p) H)
      _ _ ?_ (by field_simp)
    rw [valuation_prime_1, map_mul]
    exact hm X H
  · refine valuation_div_le_of_eq _ _ _ (algebraMap (matrices_over_subring p)[X] (assemble_coefficient_data p) X *
      (algebraMap (matrices_over_subring p)[X] (assemble_coefficient_data p) Y * algebraMap (matrices_over_subring p)[X] (assemble_coefficient_data p) H)) _ _ ?_ (by field_simp)
    rw [valuation_prime_1, map_mul, map_mul]
    calc _ ≤ aeval_preserves_congruence b true s k (algebraMap (matrices_over_subring p)[X] (assemble_coefficient_data p) X) * (mk (Real.log ‖(p : matrices_over_subring p)‖) 0 *
          (aeval_preserves_congruence b true s k (algebraMap (matrices_over_subring p)[X] (assemble_coefficient_data p) Y) *
            aeval_preserves_congruence b true s k (algebraMap (matrices_over_subring p)[X] (assemble_coefficient_data p) H))) := mul_le_mul_right (hm Y H) _
      _ = _ := by rw [map_mul]; exact mul_left_comm _ _ _

theorem valuation_div_le_max {F : Type*} [Field F] (v : Valuation F Γ) (c : Γ) (e t1 t2 y map_zeta_ratio_inv_action determinant_product_equations_of_fintype : F)
    (h : v e ≤ c * max (v t1) (v t2)) (h1 : t1 / y = map_zeta_ratio_inv_action) (h2 : t2 / y = determinant_product_equations_of_fintype) :
    v (e / y) ≤ c * max (v map_zeta_ratio_inv_action) (v determinant_product_equations_of_fintype) := by
  rcases le_total (v t1) (v t2) with h' | h'
  · rw [max_eq_right h'] at h
    exact (valuation_div_le_of_eq v c e t2 y determinant_product_equations_of_fintype h h2).trans (mul_le_mul_right (le_max_right _ _) _)
  · rw [max_eq_left h'] at h
    exact (valuation_div_le_of_eq v c e t1 y map_zeta_ratio_inv_action h h1).trans (mul_le_mul_right (le_max_left _ _) _)

theorem coordinate_derivative_difference {p : ℕ} [Fact p.Prime] (l : matrices_over_subring p → matrices_over_subring p) (hl : is_continuous_matrix_operator p l) (b : matrices_over_subring p) (s : ℝ)
    (k : ℤ) (A B : (matrices_over_subring p)[X]) (hB : B ≠ 0) :
    aeval_preserves_congruence b true s k (polynomial_coefficient_data l b A B -
        det_linear_evaluations_eq_det_mul_det l b (algebraMap (matrices_over_subring p)[X] (assemble_coefficient_data p) A / algebraMap (matrices_over_subring p)[X] (assemble_coefficient_data p) B)) ≤
      aeval_preserves_congruence b true s k (p : assemble_coefficient_data p) *
        aeval_preserves_congruence b true s k (algebraMap (matrices_over_subring p)[X] (assemble_coefficient_data p) A / algebraMap (matrices_over_subring p)[X] (assemble_coefficient_data p) B) := by
  have hM := RatFunc.denom_ne_zero (algebraMap (matrices_over_subring p)[X] (assemble_coefficient_data p) A / algebraMap (matrices_over_subring p)[X] (assemble_coefficient_data p) B)
  have hB' : algebraMap (matrices_over_subring p)[X] (assemble_coefficient_data p) B ≠ 0 := by simpa using hB
  have h_loc_9999 := RatFunc.num_div_denom
    (algebraMap (matrices_over_subring p)[X] (assemble_coefficient_data p) A / algebraMap (matrices_over_subring p)[X] (assemble_coefficient_data p) B)
  set g := algebraMap (matrices_over_subring p)[X] (assemble_coefficient_data p) A / algebraMap (matrices_over_subring p)[X] (assemble_coefficient_data p) B with hg
  have hM' : algebraMap (matrices_over_subring p)[X] (assemble_coefficient_data p) g.denom ≠ 0 := by simpa using hM
  have h_loc_4251 : A * g.denom = g.num * B := by
    apply IsFractionRing.injective (matrices_over_subring p)[X] (assemble_coefficient_data p)
    rw [map_mul, map_mul]
    rw [hg, div_eq_div_iff hM' hB'] at h_loc_9999
    exact h_loc_9999.symm
  have e : polynomial_coefficient_data l b A B - det_linear_evaluations_eq_det_mul_det l b g =
      -(polynomial_coefficient_data l b (A * g.denom) (B * g.denom) - polynomial_coefficient_data l b A B) +
        (polynomial_coefficient_data l b (g.num * B) (g.denom * B) - polynomial_coefficient_data l b g.num g.denom) := by
    rw [coordinate_derivative_num_denom, h_loc_4251, mul_comm B g.denom]
    ring
  rw [e]
  refine Valuation.map_add_le _ ?_ ?_
  · rw [Valuation.map_neg]
    exact fraction_operator_cancel_common_factor l hl b s k A B g.denom hB hM
  · have := fraction_operator_cancel_common_factor l hl b s k g.num g.denom B hM hB
    rwa [h_loc_9999] at this

theorem quotient_product_error_identity {F : Type*} [Field F] (a map_polynomial_family_comp c e adjoin_bound_of_polynomial_relation pulled_back_operator_condition bounded_polynomial_projection de deriv_eq_sum_of_weighted_sum h_arg_7642 h_loc_24191 h_arg_315 : F)
    (hb : map_polynomial_family_comp ≠ 0) (he : e ≠ 0) :
    ((map_polynomial_family_comp * e) * deriv_eq_sum_of_weighted_sum - (a * e + c * map_polynomial_family_comp) * h_arg_315) / (map_polynomial_family_comp * e) ^ 2 - (map_polynomial_family_comp * adjoin_bound_of_polynomial_relation - a * pulled_back_operator_condition) / map_polynomial_family_comp ^ 2 -
        (e * bounded_polynomial_projection - c * de) / e ^ 2 =
      (deriv_eq_sum_of_weighted_sum - h_arg_7642 - h_loc_24191) / (map_polynomial_family_comp * e) + (h_arg_7642 - a * de - adjoin_bound_of_polynomial_relation * e) / (map_polynomial_family_comp * e) +
        (h_loc_24191 - c * pulled_back_operator_condition - bounded_polynomial_projection * map_polynomial_family_comp) / (map_polynomial_family_comp * e) -
        (a * e + c * map_polynomial_family_comp) * (h_arg_315 - map_polynomial_family_comp * de - pulled_back_operator_condition * e) / ((map_polynomial_family_comp * e) * (map_polynomial_family_comp * e)) := by
  field_simp
  ring

theorem quotient_leibniz_error_identity {F : Type*} [Field F] (a map_polynomial_family_comp c e adjoin_bound_of_polynomial_relation pulled_back_operator_condition bounded_polynomial_projection de h_arg_7704 h_arg_315 : F)
    (hb : map_polynomial_family_comp ≠ 0) (he : e ≠ 0) :
    ((map_polynomial_family_comp * e) * h_arg_7704 - (a * c) * h_arg_315) / (map_polynomial_family_comp * e) ^ 2 - a / map_polynomial_family_comp * ((e * bounded_polynomial_projection - c * de) / e ^ 2) -
        c / e * ((map_polynomial_family_comp * adjoin_bound_of_polynomial_relation - a * pulled_back_operator_condition) / map_polynomial_family_comp ^ 2) =
      (h_arg_7704 - a * bounded_polynomial_projection - adjoin_bound_of_polynomial_relation * c) / (map_polynomial_family_comp * e) -
        (a * c) * (h_arg_315 - map_polynomial_family_comp * de - pulled_back_operator_condition * e) / ((map_polynomial_family_comp * e) * (map_polynomial_family_comp * e)) := by
  field_simp
  ring

theorem coordinate_derivative_transform {p : ℕ} [Fact p.Prime] (l : matrices_over_subring p → matrices_over_subring p) (hl : is_continuous_matrix_operator p l) (b : matrices_over_subring p)
    (s : ℝ) (k : ℤ) (x : assemble_coefficient_data p) (X H : (matrices_over_subring p)[X]) :
    aeval_preserves_congruence b true s k (x * (algebraMap (matrices_over_subring p)[X] (assemble_coefficient_data p) (transform_local_polynomial l b (X * H)) -
        algebraMap (matrices_over_subring p)[X] (assemble_coefficient_data p) X * algebraMap (matrices_over_subring p)[X] (assemble_coefficient_data p) (transform_local_polynomial l b H) -
        algebraMap (matrices_over_subring p)[X] (assemble_coefficient_data p) (transform_local_polynomial l b X) * algebraMap (matrices_over_subring p)[X] (assemble_coefficient_data p) H)) ≤
      aeval_preserves_congruence b true s k (p : assemble_coefficient_data p) *
        aeval_preserves_congruence b true s k (x * (algebraMap (matrices_over_subring p)[X] (assemble_coefficient_data p) X * algebraMap (matrices_over_subring p)[X] (assemble_coefficient_data p) H)) := by
  have hm := transform_leibniz_error l hl b s k X H
  simp only [← valuation_algebra_map_polynomial, map_sub, map_mul] at hm
  rw [valuation_prime_1, map_mul, map_mul]
  calc _ ≤ aeval_preserves_congruence b true s k x * (mk (Real.log ‖(p : matrices_over_subring p)‖) 0 *
        (aeval_preserves_congruence b true s k (algebraMap (matrices_over_subring p)[X] (assemble_coefficient_data p) X) *
          aeval_preserves_congruence b true s k (algebraMap (matrices_over_subring p)[X] (assemble_coefficient_data p) H))) := mul_le_mul_right hm _
    _ = _ := by
      rw [Valuation.map_mul (aeval_preserves_congruence b true s k) (algebraMap (matrices_over_subring p)[X] (assemble_coefficient_data p) X)]
      exact mul_left_comm _ _ _

theorem local_transform_add_variable {p : ℕ} [Fact p.Prime] (l : matrices_over_subring p → matrices_over_subring p) (hl : is_continuous_matrix_operator p l) (b : matrices_over_subring p)
    (s : ℝ) (k : ℤ) (X H : (matrices_over_subring p)[X]) :
    aeval_preserves_congruence b true s k (algebraMap (matrices_over_subring p)[X] (assemble_coefficient_data p) (transform_local_polynomial l b (X + H)) -
        algebraMap (matrices_over_subring p)[X] (assemble_coefficient_data p) (transform_local_polynomial l b X) - algebraMap (matrices_over_subring p)[X] (assemble_coefficient_data p) (transform_local_polynomial l b H)) ≤
      aeval_preserves_congruence b true s k (p : assemble_coefficient_data p) * max (aeval_preserves_congruence b true s k (algebraMap (matrices_over_subring p)[X] (assemble_coefficient_data p) X))
        (aeval_preserves_congruence b true s k (algebraMap (matrices_over_subring p)[X] (assemble_coefficient_data p) H)) := by
  have ha := local_transform_add_error l hl b s k X H
  simp only [← valuation_algebra_map_polynomial, map_sub] at ha
  rwa [valuation_prime_1]

theorem coordinate_derivative_add_bound {p : ℕ} [Fact p.Prime] (l : matrices_over_subring p → matrices_over_subring p) (hl : is_continuous_matrix_operator p l) (b : matrices_over_subring p)
    (s : ℝ) (k : ℤ) (g h : assemble_coefficient_data p) :
    aeval_preserves_congruence b true s k (det_linear_evaluations_eq_det_mul_det l b (g + h) - det_linear_evaluations_eq_det_mul_det l b g - det_linear_evaluations_eq_det_mul_det l b h) ≤
      aeval_preserves_congruence b true s k (p : assemble_coefficient_data p) * max (aeval_preserves_congruence b true s k g) (aeval_preserves_congruence b true s k h) := by
  have hg := RatFunc.num_div_denom g
  have hh := RatFunc.num_div_denom h
  have hB := RatFunc.denom_ne_zero g
  have hE := RatFunc.denom_ne_zero h
  have hB' : algebraMap (matrices_over_subring p)[X] (assemble_coefficient_data p) g.denom ≠ 0 := by simpa using hB
  have hle_121 : algebraMap (matrices_over_subring p)[X] (assemble_coefficient_data p) h.denom ≠ 0 := by simpa using hE
  have hsum : algebraMap (matrices_over_subring p)[X] (assemble_coefficient_data p) (g.num * h.denom + h.num * g.denom) /
      algebraMap (matrices_over_subring p)[X] (assemble_coefficient_data p) (g.denom * h.denom) = g + h := by
    conv_rhs => rw [← hg, ← hh]
    simp only [map_add, map_mul]; field_simp
  have hR := coordinate_derivative_difference l hl b s k (g.num * h.denom + h.num * g.denom) (g.denom * h.denom)
    (mul_ne_zero hB hE)
  rw [hsum] at hR
  have e : det_linear_evaluations_eq_det_mul_det l b (g + h) - det_linear_evaluations_eq_det_mul_det l b g - det_linear_evaluations_eq_det_mul_det l b h =
      -(polynomial_coefficient_data l b (g.num * h.denom + h.num * g.denom) (g.denom * h.denom) - det_linear_evaluations_eq_det_mul_det l b (g + h)) +
        (polynomial_coefficient_data l b (g.num * h.denom + h.num * g.denom) (g.denom * h.denom) -
          polynomial_coefficient_data l b g.num g.denom - polynomial_coefficient_data l b h.num h.denom) := by
    rw [coordinate_derivative_num_denom l b g, coordinate_derivative_num_denom l b h]; ring
  rw [e]
  have hmax : aeval_preserves_congruence b true s k (g + h) ≤ max (aeval_preserves_congruence b true s k g) (aeval_preserves_congruence b true s k h) :=
    Valuation.map_add _ _ _
  refine Valuation.map_add_le _ ?_ ?_
  · rw [Valuation.map_neg]
    exact hR.trans (mul_le_mul_right hmax _)
  simp only [polynomial_coefficient_data]
  rw [map_mul (algebraMap (matrices_over_subring p)[X] (assemble_coefficient_data p)) g.denom h.denom,
    map_add (algebraMap (matrices_over_subring p)[X] (assemble_coefficient_data p)) (g.num * h.denom) (h.num * g.denom),
    map_mul (algebraMap (matrices_over_subring p)[X] (assemble_coefficient_data p)) g.num h.denom,
    map_mul (algebraMap (matrices_over_subring p)[X] (assemble_coefficient_data p)) h.num g.denom,
    quotient_product_error_identity _ _ _ _ _ _ _ _ _ (algebraMap (matrices_over_subring p)[X] (assemble_coefficient_data p) (transform_local_polynomial l b (g.num * h.denom)))
      (algebraMap (matrices_over_subring p)[X] (assemble_coefficient_data p) (transform_local_polynomial l b (h.num * g.denom))) _ hB' hle_121]
  have h_mem_2380 : algebraMap (matrices_over_subring p)[X] (assemble_coefficient_data p) g.num * algebraMap (matrices_over_subring p)[X] (assemble_coefficient_data p) h.denom /
      (algebraMap (matrices_over_subring p)[X] (assemble_coefficient_data p) g.denom * algebraMap (matrices_over_subring p)[X] (assemble_coefficient_data p) h.denom) = g := by
    conv_rhs => rw [← hg]
    field_simp
  have h_loc_9044 : algebraMap (matrices_over_subring p)[X] (assemble_coefficient_data p) h.num * algebraMap (matrices_over_subring p)[X] (assemble_coefficient_data p) g.denom /
      (algebraMap (matrices_over_subring p)[X] (assemble_coefficient_data p) g.denom * algebraMap (matrices_over_subring p)[X] (assemble_coefficient_data p) h.denom) = h := by
    conv_rhs => rw [← hh]
    field_simp
  refine Valuation.map_sub_le _ (Valuation.map_add_le _ (Valuation.map_add_le _ ?_ ?_) ?_) ?_
  · have ha := local_transform_add_variable l hl b s k (g.num * h.denom) (h.num * g.denom)
    rw [map_mul (algebraMap (matrices_over_subring p)[X] (assemble_coefficient_data p)) g.num h.denom,
      map_mul (algebraMap (matrices_over_subring p)[X] (assemble_coefficient_data p)) h.num g.denom] at ha
    exact valuation_div_le_max _ _ _ _ _ _ _ _ ha h_mem_2380 h_loc_9044
  · have hm := coordinate_derivative_transform l hl b s k 1 g.num h.denom
    rw [one_mul, one_mul] at hm
    exact (valuation_div_le_of_eq _ _ _ _ _ _ hm h_mem_2380).trans (mul_le_mul_right (le_max_left _ _) _)
  · have hm := coordinate_derivative_transform l hl b s k 1 h.num g.denom
    rw [one_mul, one_mul] at hm
    exact (valuation_div_le_of_eq _ _ _ _ _ _ hm h_loc_9044).trans (mul_le_mul_right (le_max_right _ _) _)
  · have hm := coordinate_derivative_transform l hl b s k
      (algebraMap (matrices_over_subring p)[X] (assemble_coefficient_data p) g.num * algebraMap (matrices_over_subring p)[X] (assemble_coefficient_data p) h.denom +
        algebraMap (matrices_over_subring p)[X] (assemble_coefficient_data p) h.num * algebraMap (matrices_over_subring p)[X] (assemble_coefficient_data p) g.denom) g.denom h.denom
    refine (valuation_div_le_of_eq _ _ _ _ _ (g + h) hm ?_).trans (mul_le_mul_right hmax _)
    conv_rhs => rw [← hg, ← hh]
    field_simp

theorem coordinate_derivative_mul_bound {p : ℕ} [Fact p.Prime] (l : matrices_over_subring p → matrices_over_subring p) (hl : is_continuous_matrix_operator p l) (b : matrices_over_subring p)
    (s : ℝ) (k : ℤ) (g h : assemble_coefficient_data p) :
    aeval_preserves_congruence b true s k (det_linear_evaluations_eq_det_mul_det l b (g * h) - g * det_linear_evaluations_eq_det_mul_det l b h - h * det_linear_evaluations_eq_det_mul_det l b g) ≤
      aeval_preserves_congruence b true s k (p : assemble_coefficient_data p) * (aeval_preserves_congruence b true s k g * aeval_preserves_congruence b true s k h) := by
  have hg := RatFunc.num_div_denom g
  have hh := RatFunc.num_div_denom h
  have hB := RatFunc.denom_ne_zero g
  have hE := RatFunc.denom_ne_zero h
  have hB' : algebraMap (matrices_over_subring p)[X] (assemble_coefficient_data p) g.denom ≠ 0 := by simpa using hB
  have hle_121 : algebraMap (matrices_over_subring p)[X] (assemble_coefficient_data p) h.denom ≠ 0 := by simpa using hE
  have height_bound_prod : algebraMap (matrices_over_subring p)[X] (assemble_coefficient_data p) (g.num * h.num) /
      algebraMap (matrices_over_subring p)[X] (assemble_coefficient_data p) (g.denom * h.denom) = g * h := by
    conv_rhs => rw [← hg, ← hh]
    simp only [map_mul]; field_simp
  have hR := coordinate_derivative_difference l hl b s k (g.num * h.num) (g.denom * h.denom) (mul_ne_zero hB hE)
  rw [height_bound_prod] at hR
  rw [← Valuation.map_mul (aeval_preserves_congruence b true s k) g h]
  have e : det_linear_evaluations_eq_det_mul_det l b (g * h) - g * det_linear_evaluations_eq_det_mul_det l b h - h * det_linear_evaluations_eq_det_mul_det l b g =
      -(polynomial_coefficient_data l b (g.num * h.num) (g.denom * h.denom) - det_linear_evaluations_eq_det_mul_det l b (g * h)) +
        (polynomial_coefficient_data l b (g.num * h.num) (g.denom * h.denom) -
          algebraMap (matrices_over_subring p)[X] (assemble_coefficient_data p) g.num / algebraMap (matrices_over_subring p)[X] (assemble_coefficient_data p) g.denom *
            polynomial_coefficient_data l b h.num h.denom -
          algebraMap (matrices_over_subring p)[X] (assemble_coefficient_data p) h.num / algebraMap (matrices_over_subring p)[X] (assemble_coefficient_data p) h.denom *
            polynomial_coefficient_data l b g.num g.denom) := by
    rw [hg, hh, coordinate_derivative_num_denom l b g, coordinate_derivative_num_denom l b h]; ring
  rw [e]
  refine Valuation.map_add_le _ ?_ ?_
  · rw [Valuation.map_neg]
    exact hR
  simp only [polynomial_coefficient_data]
  rw [map_mul (algebraMap (matrices_over_subring p)[X] (assemble_coefficient_data p)) g.denom h.denom,
    map_mul (algebraMap (matrices_over_subring p)[X] (assemble_coefficient_data p)) g.num h.num,
    quotient_leibniz_error_identity _ _ _ _ _ _ _ _ _ _ hB' hle_121]
  refine Valuation.map_sub_le _ ?_ ?_
  · have hm := coordinate_derivative_transform l hl b s k 1 g.num h.num
    rw [one_mul, one_mul] at hm
    refine valuation_div_le_of_eq _ _ _ _ _ _ hm ?_
    conv_rhs => rw [← hg, ← hh]
    field_simp
  · have hm := coordinate_derivative_transform l hl b s k
      (algebraMap (matrices_over_subring p)[X] (assemble_coefficient_data p) g.num * algebraMap (matrices_over_subring p)[X] (assemble_coefficient_data p) h.num) g.denom h.denom
    refine valuation_div_le_of_eq _ _ _ _ _ _ hm ?_
    conv_rhs => rw [← hg, ← hh]
    field_simp

theorem coordinate_derivative_error_bound {p : ℕ} [Fact p.Prime] (l : matrices_over_subring p → matrices_over_subring p) (hl : is_continuous_matrix_operator p l) (b : matrices_over_subring p)
    (s : ℝ) (k : ℤ) :
    aeval_preserves_congruence b true s k (det_linear_evaluations_eq_det_mul_det l b (p : assemble_coefficient_data p) - p) ≤
      aeval_preserves_congruence b true s k (p : assemble_coefficient_data p) * aeval_preserves_congruence b true s k (p : assemble_coefficient_data p) := by
  have hp0 : (p : matrices_over_subring p) ≠ 0 := by exact_mod_cast (Fact.out : p.Prime).ne_zero
  have hp : algebraMap (matrices_over_subring p)[X] (assemble_coefficient_data p) (C (p : matrices_over_subring p)) / algebraMap (matrices_over_subring p)[X] (assemble_coefficient_data p) 1 =
      (p : assemble_coefficient_data p) := by simp
  have hR := coordinate_derivative_difference l hl b s k (C (p : matrices_over_subring p)) 1 one_ne_zero
  rw [hp] at hR
  have hQ : polynomial_coefficient_data l b (C (p : matrices_over_subring p)) 1 - (p : assemble_coefficient_data p) =
      algebraMap (matrices_over_subring p)[X] (assemble_coefficient_data p) (C ((p : matrices_over_subring p) * (l p - 1 - l 1))) := by
    unfold polynomial_coefficient_data
    rw [← C_1, transform_constant, transform_constant]
    simp only [map_one, one_mul, one_pow, div_one, mul_sub, mul_one, map_sub, map_mul]
    simp
    ring
  have e : det_linear_evaluations_eq_det_mul_det l b (p : assemble_coefficient_data p) - p =
      -(polynomial_coefficient_data l b (C (p : matrices_over_subring p)) 1 - det_linear_evaluations_eq_det_mul_det l b (p : assemble_coefficient_data p)) +
        (polynomial_coefficient_data l b (C (p : matrices_over_subring p)) 1 - p) := by ring
  rw [e]
  refine Valuation.map_add_le _ (by rw [Valuation.map_neg]; exact hR) ?_
  rw [hQ, valuation_algebra_map_polynomial, valuation_prime_1]
  have h1 : ‖l 1‖ ≤ ‖(p : matrices_over_subring p)‖ := by
    have := hl.1 1 1 one_ne_zero one_ne_zero
    rwa [mul_one, sub_sub, ← two_mul, show l 1 - 2 * l 1 = -l 1 by ring, norm_neg] at this
  have h2 : ‖l p - 1 - l 1‖ ≤ ‖(p : matrices_over_subring p)‖ := by
    rw [sub_eq_add_neg (l p - 1)]
    exact (norm_add_le_max_2 _ _).trans (max_le hl.2.2 (by rwa [norm_neg]))
  by_cases he : (p : matrices_over_subring p) * (l p - 1 - l 1) = 0
  · rw [he, C_0]
    simp [exists_uniform_exponent_for_matrix_coefficients, ex]
  rw [gauss_value_constant b _ s k he]
  have hb : ‖(p : matrices_over_subring p) * (l p - 1 - l 1)‖ ≤ ‖(p : matrices_over_subring p)‖ * ‖(p : matrices_over_subring p)‖ := by
    rw [norm_mul]; exact mul_le_mul_of_nonneg_left h2 (norm_nonneg _)
  simpa using weighted_error_le_prime_mul s k 0 _ _ he hp0 hb

theorem weighted_fiber_estimate_of_continuous_operator (p : ℕ) [Fact p.Prime] (l : matrices_over_subring p → matrices_over_subring p) (hl : is_continuous_matrix_operator p l) (b : matrices_over_subring p) (s : ℝ)
    (k : ℤ) : WeightedFiberEstimate p (aeval_preserves_congruence b true s k) (det_linear_evaluations_eq_det_mul_det l b) :=
  ⟨coordinate_derivative_add_bound l hl b s k, coordinate_derivative_mul_bound l hl b s k, coordinate_derivative_error_bound l hl b s k⟩

theorem matrix_norm_add_le_max {p : ℕ} [Fact p.Prime] (x y : matrices_over_subring p) : ‖x + y‖ ≤ max ‖x‖ ‖y‖ :=
  PadicAlgCl.isNonarchimedean p x y

theorem horizontal_mul_horizontal (x y : ℝ) : mk x 0 * mk y 0 = mk (x + y) 0 := by
  unfold mk
  rw [← WithZero.coe_mul, ← ofAdd_add]
  rfl

theorem mk_zero_mono {x y : ℝ} (h : x ≤ y) : mk x 0 ≤ mk y 0 := by
  unfold mk
  rw [WithZero.coe_le_coe, Multiplicative.ofAdd_le]
  exact Prod.Lex.toLex_mono ⟨h, le_rfl⟩

theorem mk_zero_pow_1 (x : ℝ) (n : ℕ) : mk x 0 ^ n = mk (n * x) 0 := by
  induction n with
  | zero =>
    simp only [pow_zero, Nat.cast_zero, zero_mul]
    rfl
  | succ n ih =>
    rw [pow_succ, ih, horizontal_mul_horizontal]
    congr 1
    push_cast
    ring

theorem norm_sum_le_uniform_bound {p : ℕ} [Fact p.Prime] {ι : Type*} (s : Finset ι) (f : ι → matrices_over_subring p)
    {M : ℝ} (hM : 0 ≤ M) (h : ∀ i ∈ s, ‖f i‖ ≤ M) : ‖∑ i ∈ s, f i‖ ≤ M := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hM
  | insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact (matrix_norm_add_le_max _ _).trans (max_le (h i (Finset.mem_insert_self _ _))
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj)))

theorem norm_operator_one_le_prime {p : ℕ} [Fact p.Prime] {l : matrices_over_subring p → matrices_over_subring p} (hl : is_continuous_matrix_operator p l) :
    ‖l 1‖ ≤ ‖(p : matrices_over_subring p)‖ := by
  have h := hl.1 1 1 one_ne_zero one_ne_zero
  have e : l (1 * 1) - l 1 - l 1 = -l 1 := by rw [mul_one]; ring
  rwa [e, norm_neg] at h

theorem nat_cast_norm_bound {p : ℕ} [Fact p.Prime] (j : ℕ) : ‖(j : matrices_over_subring p)‖ ≤ 1 := by
  induction j with
  | zero => simp
  | succ j ih =>
    push_cast
    exact (matrix_norm_add_le_max _ _).trans (max_le ih norm_one.le)

theorem norm_nat_mul_log_le_prime {p : ℕ} [Fact p.Prime] {l : matrices_over_subring p → matrices_over_subring p} (hl : is_continuous_matrix_operator p l) (j : ℕ) :
    ‖(j : matrices_over_subring p) * l j‖ ≤ ‖(p : matrices_over_subring p)‖ := by
  induction j with
  | zero => simp
  | succ j ih =>
    have h2 := hl.2.1 (j : matrices_over_subring p) 1
    have hm : max ‖(j : matrices_over_subring p)‖ ‖(1 : matrices_over_subring p)‖ ≤ 1 := max_le (nat_cast_norm_bound j) norm_one.le
    have h3 : ‖((j : matrices_over_subring p) + 1) * l ((j : matrices_over_subring p) + 1) - (j : matrices_over_subring p) * l j - 1 * l 1‖ ≤
        ‖(p : matrices_over_subring p)‖ :=
      h2.trans ((mul_le_mul_of_nonneg_left hm (norm_nonneg _)).trans (le_of_eq (mul_one _)))
    have e : ((j + 1 : ℕ) : matrices_over_subring p) * l ((j + 1 : ℕ) : matrices_over_subring p) =
        (((j : matrices_over_subring p) + 1) * l ((j : matrices_over_subring p) + 1) - (j : matrices_over_subring p) * l j - 1 * l 1) +
          ((j : matrices_over_subring p) * l j + 1 * l 1) := by push_cast; ring
    rw [e]
    refine (matrix_norm_add_le_max _ _).trans (max_le h3 ((matrix_norm_add_le_max _ _).trans (max_le ih ?_)))
    simpa using norm_operator_one_le_prime hl

theorem norm_log_power_error {p : ℕ} [Fact p.Prime] {l : matrices_over_subring p → matrices_over_subring p} (hl : is_continuous_matrix_operator p l) {β : matrices_over_subring p}
    (hβ : β ≠ 0) (m : ℕ) : ‖l (β ^ m) - (m : matrices_over_subring p) * l β‖ ≤ ‖(p : matrices_over_subring p)‖ := by
  induction m with
  | zero => simpa using norm_operator_one_le_prime hl
  | succ m ih =>
    have h := hl.1 (β ^ m) β (pow_ne_zero _ hβ) hβ
    have e : l (β ^ (m + 1)) - ((m + 1 : ℕ) : matrices_over_subring p) * l β =
        (l (β ^ m * β) - l (β ^ m) - l β) + (l (β ^ m) - (m : matrices_over_subring p) * l β) := by
      rw [pow_succ]; push_cast; ring
    rw [e]
    exact (matrix_norm_add_le_max _ _).trans (max_le h ih)

theorem finite_sum_log_defect_bound {p : ℕ} [Fact p.Prime] {l : matrices_over_subring p → matrices_over_subring p} (hl : is_continuous_matrix_operator p l) {ι : Type*}
    (s : Finset ι) (f : ι → matrices_over_subring p) {M : ℝ} (hM : 0 ≤ M) (h : ∀ i ∈ s, ‖f i‖ ≤ M) :
    ‖(∑ i ∈ s, f i) * l (∑ i ∈ s, f i) - ∑ i ∈ s, f i * l (f i)‖ ≤ ‖(p : matrices_over_subring p)‖ * M := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.sum_empty, Finset.sum_empty, zero_mul, sub_zero, norm_zero]
    exact mul_nonneg (norm_nonneg _) hM
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    have hi' := h i (Finset.mem_insert_self _ _)
    have hs : ∀ j ∈ s, ‖f j‖ ≤ M := fun j hj => h j (Finset.mem_insert_of_mem hj)
    have hS := norm_sum_le_uniform_bound s f hM hs
    have h3 : ‖(f i + ∑ j ∈ s, f j) * l (f i + ∑ j ∈ s, f j) - f i * l (f i) -
        (∑ j ∈ s, f j) * l (∑ j ∈ s, f j)‖ ≤ ‖(p : matrices_over_subring p)‖ * M :=
      (hl.2.1 (f i) (∑ j ∈ s, f j)).trans
        (mul_le_mul_of_nonneg_left (max_le hi' hS) (norm_nonneg _))
    have e : (f i + ∑ j ∈ s, f j) * l (f i + ∑ j ∈ s, f j) -
        (f i * l (f i) + ∑ j ∈ s, f j * l (f j)) =
        ((f i + ∑ j ∈ s, f j) * l (f i + ∑ j ∈ s, f j) - f i * l (f i) -
          (∑ j ∈ s, f j) * l (∑ j ∈ s, f j)) +
        ((∑ j ∈ s, f j) * l (∑ j ∈ s, f j) - ∑ j ∈ s, f j * l (f j)) := by ring
    rw [e]
    exact (matrix_norm_add_le_max _ _).trans (max_le h3 (ih hs))

theorem binomial_log_term_bound {p : ℕ} [Fact p.Prime] {l : matrices_over_subring p → matrices_over_subring p} (hl : is_continuous_matrix_operator p l) (c β : matrices_over_subring p)
    (hβ : β ≠ 0) (n k : ℕ) {M : ℝ} (hM : 0 ≤ M) (hc : k ≤ n → ‖c * β ^ (n - k)‖ ≤ M) :
    ‖c * (n.choose k : matrices_over_subring p) * β ^ (n - k) * l (c * (n.choose k : matrices_over_subring p) * β ^ (n - k)) -
      c * (n.choose k : matrices_over_subring p) * β ^ (n - k) * (l c + ((n - k : ℕ) : matrices_over_subring p) * l β)‖ ≤
      ‖(p : matrices_over_subring p)‖ * M := by
  have h_loc_18412 : 0 ≤ ‖(p : matrices_over_subring p)‖ * M := mul_nonneg (norm_nonneg _) hM
  by_cases analytic_bound_of_normalizer_reduction : k ≤ n
  swap
  · rw [Nat.choose_eq_zero_of_lt (not_le.mp analytic_bound_of_normalizer_reduction)]
    simpa using h_loc_18412
  by_cases hc0 : c = 0
  · simpa [hc0] using h_loc_18412
  set C : matrices_over_subring p := (n.choose k : matrices_over_subring p) with h_loc_13171
  set q : matrices_over_subring p := β ^ (n - k) with hq
  have analytic_geometry : C ≠ 0 := Nat.cast_ne_zero.mpr (Nat.choose_pos analytic_bound_of_normalizer_reduction).ne'
  have tan_101 : q ≠ 0 := pow_ne_zero _ hβ
  have h_le_1542 : ‖C‖ ≤ 1 := nat_cast_norm_bound _
  have hT : ‖c * C * q‖ ≤ M := by
    have := hc analytic_bound_of_normalizer_reduction
    rw [norm_mul] at this
    rw [norm_mul, norm_mul]
    calc ‖c‖ * ‖C‖ * ‖q‖ ≤ ‖c‖ * 1 * ‖q‖ := by gcongr
      _ ≤ M := by rw [mul_one]; exact this
  have e : c * C * q * l (c * C * q) - c * C * q * (l c + ((n - k : ℕ) : matrices_over_subring p) * l β) =
      ((c * C * q * (l (c * (C * q)) - l c - l (C * q)) +
        c * C * q * (l (C * q) - l C - l q)) +
        c * C * q * (l q - ((n - k : ℕ) : matrices_over_subring p) * l β)) + c * q * (C * l C) := by
    rw [← mul_assoc c C q]; ring
  rw [e]
  have evr_100 : ‖c * C * q * (l (c * (C * q)) - l c - l (C * q))‖ ≤ ‖(p : matrices_over_subring p)‖ * M := by
    rw [norm_mul, mul_comm ‖(p : matrices_over_subring p)‖]
    exact mul_le_mul hT (hl.1 _ _ hc0 (mul_ne_zero analytic_geometry tan_101)) (norm_nonneg _) hM
  have blm_100 : ‖c * C * q * (l (C * q) - l C - l q)‖ ≤ ‖(p : matrices_over_subring p)‖ * M := by
    rw [norm_mul, mul_comm ‖(p : matrices_over_subring p)‖]
    exact mul_le_mul hT (hl.1 _ _ analytic_geometry tan_101) (norm_nonneg _) hM
  have def_100 : ‖c * C * q * (l q - ((n - k : ℕ) : matrices_over_subring p) * l β)‖ ≤ ‖(p : matrices_over_subring p)‖ * M := by
    rw [norm_mul, mul_comm ‖(p : matrices_over_subring p)‖]
    exact mul_le_mul hT (norm_log_power_error hl hβ _) (norm_nonneg _) hM
  have par_102 : ‖c * q * (C * l C)‖ ≤ ‖(p : matrices_over_subring p)‖ * M := by
    rw [norm_mul, mul_comm ‖(p : matrices_over_subring p)‖]
    exact mul_le_mul (hc analytic_bound_of_normalizer_reduction) (norm_nat_mul_log_le_prime hl _) (norm_nonneg _) hM
  exact (matrix_norm_add_le_max _ _).trans (max_le ((matrix_norm_add_le_max _ _).trans
    (max_le ((matrix_norm_add_le_max _ _).trans (max_le evr_100 blm_100)) def_100)) par_102)

theorem gauss_value_polynomial {p : ℕ} [Fact p.Prime] (a : matrices_over_subring p) (s : ℝ) (P : (matrices_over_subring p)[X]) :
    aeval_preserves_congruence a true s 0 (algebraMap (matrices_over_subring p)[X] (assemble_coefficient_data p) P) = exists_uniform_exponent_for_matrix_coefficients a true s 0 P :=
  Classical.choose_spec (coefficient_specialization_eq p a true s 0) P

theorem gauss_value_polynomial_bound {p : ℕ} [Fact p.Prime] (a : matrices_over_subring p) (s : ℝ) (P : (matrices_over_subring p)[X]) (n : ℕ)
    (hn : (ex a P).coeff n ≠ 0) :
    mk (Real.log ‖(ex a P).coeff n‖ + n * s) 0 ≤
      aeval_preserves_congruence a true s 0 (algebraMap (matrices_over_subring p)[X] (assemble_coefficient_data p) P) := by
  rw [gauss_value_polynomial]
  unfold exists_uniform_exponent_for_matrix_coefficients
  have h := Finset.le_sup (f := fun n : ℕ => mk ((if true then Real.log ‖(ex a P).coeff n‖ else 0) +
    (n : ℝ) * s) (0 * (n : ℤ))) (mem_support_iff.mpr hn)
  simpa using h

theorem gauss_value_le_radius {p : ℕ} [Fact p.Prime] (a : matrices_over_subring p) (s t : ℝ) (P : (matrices_over_subring p)[X])
    (h : ∀ n, (ex a P).coeff n ≠ 0 → Real.log ‖(ex a P).coeff n‖ + n * s ≤ t) :
    aeval_preserves_congruence a true s 0 (algebraMap (matrices_over_subring p)[X] (assemble_coefficient_data p) P) ≤ mk t 0 := by
  rw [gauss_value_polynomial]
  unfold exists_uniform_exponent_for_matrix_coefficients
  refine Finset.sup_le fun n hn => ?_
  simp only [↓reduceIte, zero_mul]
  exact mk_zero_mono (h n (mem_support_iff.mp hn))

theorem gauss_constant_le {p : ℕ} [Fact p.Prime] (a : matrices_over_subring p) (s t : ℝ) (e : matrices_over_subring p)
    (he : ‖e‖ ≤ Real.exp t) :
    aeval_preserves_congruence a true s 0 (algebraMap (matrices_over_subring p)[X] (assemble_coefficient_data p) (C e)) ≤ mk t 0 := by
  refine gauss_value_le_radius a s t _ fun n hn => ?_
  simp only [ex, C_comp, coeff_C] at hn ⊢
  split_ifs at hn ⊢ with h0
  · subst h0
    have hpos : 0 < ‖e‖ := norm_pos_iff.mpr hn
    simpa using (Real.log_le_iff_le_exp hpos).mpr he
  · exact absurd rfl hn

theorem gauss_prime_lower_bound {p : ℕ} [Fact p.Prime] (a : matrices_over_subring p) (s : ℝ) :
    mk (Real.log ‖(p : matrices_over_subring p)‖) 0 ≤ aeval_preserves_congruence a true s 0 (p : assemble_coefficient_data p) := by
  have hp : (p : matrices_over_subring p) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  have e : (p : assemble_coefficient_data p) = algebraMap (matrices_over_subring p)[X] (assemble_coefficient_data p) (C (p : matrices_over_subring p)) := by simp
  have h := gauss_value_polynomial_bound a s (C (p : matrices_over_subring p)) 0 (by simpa [ex] using hp)
  rw [e]
  simpa [ex] using h

theorem gauss_shifted_variable_le {p : ℕ} [Fact p.Prime] (a b : matrices_over_subring p) (s : ℝ) (hb : ‖b - a‖ ≤ Real.exp s) :
    aeval_preserves_congruence a true s 0 (algebraMap (matrices_over_subring p)[X] (assemble_coefficient_data p) (X - C b)) ≤ mk s 0 := by
  refine gauss_value_le_radius a s s _ fun n hn => ?_
  rcases n with _ | _ | n
  · simp only [ex, sub_comp, X_comp, C_comp, coeff_sub, coeff_add, coeff_X_zero, coeff_C_zero,
      zero_add] at hn ⊢
    have hpos : 0 < ‖a - b‖ := norm_pos_iff.mpr hn
    rw [norm_sub_rev] at hpos
    have := (Real.log_le_iff_le_exp hpos).mpr hb
    rw [norm_sub_rev]
    simpa using this
  · simp [ex, coeff_X] at hn ⊢
  · exfalso
    apply hn
    simp [ex, coeff_X]

theorem gauss_polynomial_bound {p : ℕ} [Fact p.Prime] (a b : matrices_over_subring p) (s t : ℝ) (hb : ‖b - a‖ ≤ Real.exp s)
    (N : ℕ) (e : ℕ → matrices_over_subring p) (h : ∀ k ∈ Finset.range N, ‖e k‖ ≤ Real.exp (t - k * s)) :
    aeval_preserves_congruence a true s 0 (algebraMap (matrices_over_subring p)[X] (assemble_coefficient_data p) (∑ k ∈ Finset.range N, C (e k) * (X - C b) ^ k)) ≤
      mk t 0 := by
  rw [map_sum]
  refine Valuation.map_sum_le _ fun k hk => ?_
  rw [map_mul, map_pow, Valuation.map_mul, Valuation.map_pow]
  calc _ ≤ mk (t - k * s) 0 * mk s 0 ^ k :=
        mul_le_mul' (gauss_constant_le a s _ _ (h k hk)) (pow_le_pow_left' (gauss_shifted_variable_le a b s hb) k)
    _ = mk t 0 := by
        rw [mk_zero_pow_1, horizontal_mul_horizontal]
        congr 1
        ring

theorem translated_polynomial_nat_degree {p : ℕ} [Fact p.Prime] (a : matrices_over_subring p) (P : (matrices_over_subring p)[X]) :
    (ex a P).natDegree = P.natDegree := by
  rw [ex, ← taylor_apply, natDegree_taylor]

theorem expansion_change_center_coeff {p : ℕ} [Fact p.Prime] (a b : matrices_over_subring p) (P : (matrices_over_subring p)[X]) (k : ℕ) :
    (ex b P).coeff k = ∑ n ∈ Finset.range (P.natDegree + 1),
      (ex a P).coeff n * (n.choose k : matrices_over_subring p) * (b - a) ^ (n - k) := by
  have e1 : ex b P = taylor (b - a) (ex a P) := by
    simp only [ex, ← taylor_apply, taylor_taylor, sub_add_cancel]
  rw [e1, taylor_coeff, hasseDeriv_apply, eval_sum,
    sum_over_range' _ (fun n => by simp) (P.natDegree + 1)
      (by rw [translated_polynomial_nat_degree]; exact Nat.lt_succ_self _)]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [eval_monomial]
  ring

theorem comp_sum_monomials {p : ℕ} [Fact p.Prime] (N : ℕ) (f : ℕ → matrices_over_subring p) (q : (matrices_over_subring p)[X]) :
    (∑ n ∈ Finset.range N, C (f n) * X ^ n).comp q = ∑ n ∈ Finset.range N, C (f n) * q ^ n := by
  simp [sum_comp, mul_comp]

theorem operator_taylor_expansion {p : ℕ} [Fact p.Prime] (l : matrices_over_subring p → matrices_over_subring p) (b : matrices_over_subring p) (P : (matrices_over_subring p)[X]) :
    transform_local_polynomial l b P = ∑ k ∈ Finset.range (P.natDegree + 1),
      C ((ex b P).coeff k * l ((ex b P).coeff k)) * (X - C b) ^ k := by
  rw [transform_local_polynomial, sum_over_range' _ (fun n => by simp) (P.natDegree + 1)
    (by rw [translated_polynomial_nat_degree]; exact Nat.lt_succ_self _), comp_sum_monomials]

theorem taylor_sum_eq_self {p : ℕ} [Fact p.Prime] (a : matrices_over_subring p) (P : (matrices_over_subring p)[X]) :
    P = ∑ n ∈ Finset.range (P.natDegree + 1), C ((ex a P).coeff n) * (X - C a) ^ n := by
  have e1 : P = (ex a P).comp (X - C a) := by
    rw [ex, comp_assoc]
    simp
  conv_lhs => rw [e1, as_sum_range_C_mul_X_pow' (ex a P)
    (by rw [translated_polynomial_nat_degree]; exact Nat.lt_succ_self (P.natDegree))]
  rw [comp_sum_monomials]

theorem shifted_power_binomial_expansion {p : ℕ} [Fact p.Prime] (a b : matrices_over_subring p) (N n : ℕ) (hn : n < N) :
    ∑ k ∈ Finset.range N, C ((n.choose k : matrices_over_subring p) * (b - a) ^ (n - k)) * (X - C b) ^ k =
      (X - C a) ^ n := by
  have e : X - C a = (X - C b) + C (b - a) := by rw [C_sub]; ring
  have hsub : Finset.range (n + 1) ⊆ Finset.range N := fun x hx => by
    simp only [Finset.mem_range] at hx ⊢; omega
  rw [e, add_pow, ← Finset.sum_subset hsub (fun k _ hk => ?_)]
  · refine Finset.sum_congr rfl fun k _ => ?_
    simp only [map_mul, map_pow, map_natCast]
    ring
  · rw [Finset.mem_range, not_lt] at hk
    rw [Nat.choose_eq_zero_of_lt (by omega)]
    simp

theorem binomial_shift_derivative_identity {p : ℕ} [Fact p.Prime] (a b : matrices_over_subring p) (N n : ℕ) (hn : n < N) :
    ∑ k ∈ Finset.range N,
      C (((n - k : ℕ) : matrices_over_subring p) * (n.choose k : matrices_over_subring p) * (b - a) ^ (n - k)) * (X - C b) ^ k =
      C (b - a) * (n : (matrices_over_subring p)[X]) * (X - C a) ^ (n - 1) := by
  rcases n with _ | m
  · simp
  rw [Nat.add_one_sub_one, ← shifted_power_binomial_expansion a b N m (by omega), Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  have log_height_nat_cast_le_finrank_mul : ((m + 1 - k : ℕ) : matrices_over_subring p) * ((m + 1).choose k : matrices_over_subring p) =
      ((m + 1 : ℕ) : matrices_over_subring p) * (m.choose k : matrices_over_subring p) := by
    rw [← Nat.cast_mul, ← Nat.cast_mul, mul_comm, ← Nat.choose_mul_succ_eq, mul_comm]
  by_cases hk : k ≤ m
  · have hp : (b - a) ^ (m + 1 - k) = (b - a) * (b - a) ^ (m - k) := by
      rw [Nat.sub_add_comm hk, pow_succ, mul_comm]
    rw [log_height_nat_cast_le_finrank_mul, hp]
    simp only [map_mul, map_pow, map_natCast]
    ring
  · rw [not_le] at hk
    have h0 : ((m + 1 - k : ℕ) : matrices_over_subring p) * ((m + 1).choose k : matrices_over_subring p) = 0 := by
      rw [log_height_nat_cast_le_finrank_mul, Nat.choose_eq_zero_of_lt hk]; simp
    rw [h0, Nat.choose_eq_zero_of_lt hk]
    simp

theorem derivative_expansion_sum {p : ℕ} [Fact p.Prime] (a : matrices_over_subring p) (P : (matrices_over_subring p)[X]) :
    derivative P = ∑ n ∈ Finset.range (P.natDegree + 1),
      C ((ex a P).coeff n) * ((n : (matrices_over_subring p)[X]) * (X - C a) ^ (n - 1)) := by
  conv_lhs => rw [taylor_sum_eq_self a P]
  rw [derivative_sum]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [derivative_C_mul, derivative_pow]
  simp

theorem sum_polynomials_collect_coefficients {p : ℕ} [Fact p.Prime] (N : ℕ) (w : ℕ → matrices_over_subring p) (u : ℕ → ℕ → matrices_over_subring p)
    (Y : (matrices_over_subring p)[X]) :
    ∑ n ∈ Finset.range N, C (w n) * ∑ k ∈ Finset.range N, C (u n k) * Y ^ k =
      ∑ k ∈ Finset.range N, C (∑ n ∈ Finset.range N, w n * u n k) * Y ^ k := by
  simp only [Finset.mul_sum, map_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun n _ => ?_
  rw [C_mul]
  ring

theorem center_difference_mul_derivative {p : ℕ} [Fact p.Prime] (l : matrices_over_subring p → matrices_over_subring p) (a b : matrices_over_subring p) (P : (matrices_over_subring p)[X]) :
    transform_local_polynomial l b P - transform_local_polynomial l a P - C ((b - a) * l (b - a)) * derivative P =
      ∑ k ∈ Finset.range (P.natDegree + 1), C ((ex b P).coeff k * l ((ex b P).coeff k) -
        ∑ n ∈ Finset.range (P.natDegree + 1), (ex a P).coeff n * (n.choose k : matrices_over_subring p) *
          (b - a) ^ (n - k) * (l ((ex a P).coeff n) + ((n - k : ℕ) : matrices_over_subring p) * l (b - a))) *
        (X - C b) ^ k := by
  have hA : transform_local_polynomial l a P = ∑ k ∈ Finset.range (P.natDegree + 1),
      C (∑ n ∈ Finset.range (P.natDegree + 1), (ex a P).coeff n * l ((ex a P).coeff n) *
        ((n.choose k : matrices_over_subring p) * (b - a) ^ (n - k))) * (X - C b) ^ k := by
    rw [operator_taylor_expansion l a P, ← sum_polynomials_collect_coefficients]
    refine Finset.sum_congr rfl fun n hn => ?_
    rw [shifted_power_binomial_expansion a b _ n (Finset.mem_range.mp hn)]
  have hB : C ((b - a) * l (b - a)) * derivative P = ∑ k ∈ Finset.range (P.natDegree + 1),
      C (∑ n ∈ Finset.range (P.natDegree + 1), (ex a P).coeff n * l (b - a) *
        (((n - k : ℕ) : matrices_over_subring p) * (n.choose k : matrices_over_subring p) * (b - a) ^ (n - k))) * (X - C b) ^ k := by
    rw [derivative_expansion_sum a P, Finset.mul_sum _ _ (C ((b - a) * l (b - a))), ← sum_polynomials_collect_coefficients]
    refine Finset.sum_congr rfl fun n hn => ?_
    rw [binomial_shift_derivative_identity a b _ n (Finset.mem_range.mp hn)]
    rw [C_mul, C_mul]
    ring
  rw [operator_taylor_expansion l b P, hA, hB, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← sub_mul, ← sub_mul, ← C_sub, ← C_sub]
  congr 2
  rw [sub_sub, ← Finset.sum_add_distrib]
  congr 1
  exact Finset.sum_congr rfl fun n _ => by ring

theorem norm_mul_pow_le_exp {p : ℕ} [Fact p.Prime] (c β : matrices_over_subring p) (s L : ℝ) (n k : ℕ) (analytic_bound_of_normalizer_reduction : k ≤ n)
    (hc : ‖c‖ ≤ Real.exp (L - n * s)) (hβ : ‖β‖ ≤ Real.exp s) :
    ‖c * β ^ (n - k)‖ ≤ Real.exp (L - k * s) := by
  rw [norm_mul, norm_pow]
  calc ‖c‖ * ‖β‖ ^ (n - k) ≤ Real.exp (L - n * s) * Real.exp s ^ (n - k) := by gcongr
    _ = Real.exp (L - k * s) := by
      rw [← Real.exp_nat_mul, ← Real.exp_add, Nat.cast_sub analytic_bound_of_normalizer_reduction]
      congr 1
      ring

theorem gauss_bound_operator_image {p : ℕ} [Fact p.Prime] (l : matrices_over_subring p → matrices_over_subring p) (hl : is_continuous_matrix_operator p l) (a b : matrices_over_subring p)
    (s : ℝ) (hb : ‖b - a‖ ≤ Real.exp s) (hba : b ≠ a) (P : (matrices_over_subring p)[X]) :
    aeval_preserves_congruence a true s 0 (algebraMap (matrices_over_subring p)[X] (assemble_coefficient_data p)
      (transform_local_polynomial l b P - transform_local_polynomial l a P - C ((b - a) * l (b - a)) * derivative P)) ≤
      aeval_preserves_congruence a true s 0 (p : assemble_coefficient_data p) * aeval_preserves_congruence a true s 0 (algebraMap (matrices_over_subring p)[X] (assemble_coefficient_data p) P) := by
  by_cases hP : P = 0
  · subst hP
    simp [transform_local_polynomial, ex]
  have hex : ex a P ≠ 0 := by
    intro h
    apply hP
    rw [taylor_sum_eq_self a P]
    simp [h]
  obtain ⟨n0, form_nonneg_of_mem, hmax⟩ := Finset.exists_max_image (ex a P).support
    (fun n => Real.log ‖(ex a P).coeff n‖ + n * s) (Polynomial.nonempty_support_iff.mpr hex)
  have hc : ∀ n, ‖(ex a P).coeff n‖ ≤
      Real.exp (Real.log ‖(ex a P).coeff n0‖ + n0 * s - n * s) := by
    intro n
    by_cases h0 : (ex a P).coeff n = 0
    · rw [h0, norm_zero]; exact (Real.exp_pos _).le
    · have h1 := hmax n (mem_support_iff.mpr h0)
      have hpos : 0 < ‖(ex a P).coeff n‖ := norm_pos_iff.mpr h0
      rw [← Real.log_le_iff_le_exp hpos]
      linarith
  have hβ : b - a ≠ 0 := sub_ne_zero.mpr hba
  have hp : (p : matrices_over_subring p) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  have hlo_101 : ∀ k ∈ Finset.range (P.natDegree + 1),
      ‖(ex b P).coeff k * l ((ex b P).coeff k) -
        ∑ n ∈ Finset.range (P.natDegree + 1), (ex a P).coeff n * (n.choose k : matrices_over_subring p) *
          (b - a) ^ (n - k) * (l ((ex a P).coeff n) + ((n - k : ℕ) : matrices_over_subring p) * l (b - a))‖ ≤
        Real.exp (Real.log ‖(p : matrices_over_subring p)‖ + (Real.log ‖(ex a P).coeff n0‖ + n0 * s) - k * s) := by
    intro k _
    have hM : 0 ≤ Real.exp (Real.log ‖(ex a P).coeff n0‖ + n0 * s - k * s) :=
      (Real.exp_pos _).le
    have hT : ∀ n ∈ Finset.range (P.natDegree + 1),
        ‖(ex a P).coeff n * (n.choose k : matrices_over_subring p) * (b - a) ^ (n - k)‖ ≤
          Real.exp (Real.log ‖(ex a P).coeff n0‖ + n0 * s - k * s) := by
      intro n _
      by_cases analytic_bound_of_normalizer_reduction : k ≤ n
      · have h1 := norm_mul_pow_le_exp _ _ s _ n k analytic_bound_of_normalizer_reduction (hc n) hb
        rw [norm_mul, norm_mul]
        rw [norm_mul] at h1
        calc _ ≤ ‖(ex a P).coeff n‖ * 1 * ‖(b - a) ^ (n - k)‖ := by
              gcongr
              exact nat_cast_norm_bound _
          _ ≤ _ := by rw [mul_one]; exact h1
      · rw [Nat.choose_eq_zero_of_lt (not_le.mp analytic_bound_of_normalizer_reduction)]
        simpa using hM
    have h1 := finite_sum_log_defect_bound hl (Finset.range (P.natDegree + 1))
      (fun n => (ex a P).coeff n * (n.choose k : matrices_over_subring p) * (b - a) ^ (n - k)) hM hT
    rw [← expansion_change_center_coeff] at h1
    have h2 : ‖∑ n ∈ Finset.range (P.natDegree + 1),
        (ex a P).coeff n * (n.choose k : matrices_over_subring p) * (b - a) ^ (n - k) *
          l ((ex a P).coeff n * (n.choose k : matrices_over_subring p) * (b - a) ^ (n - k)) -
        ∑ n ∈ Finset.range (P.natDegree + 1), (ex a P).coeff n * (n.choose k : matrices_over_subring p) *
          (b - a) ^ (n - k) * (l ((ex a P).coeff n) + ((n - k : ℕ) : matrices_over_subring p) * l (b - a))‖ ≤
        ‖(p : matrices_over_subring p)‖ * Real.exp (Real.log ‖(ex a P).coeff n0‖ + n0 * s - k * s) := by
      rw [← Finset.sum_sub_distrib]
      exact norm_sum_le_uniform_bound _ _ (mul_nonneg (norm_nonneg _) hM) fun n _ =>
        binomial_log_term_bound hl _ _ hβ n k hM fun analytic_bound_of_normalizer_reduction => norm_mul_pow_le_exp _ _ s _ n k analytic_bound_of_normalizer_reduction (hc n) hb
    have e : ∀ x y z : matrices_over_subring p, x - z = (x - y) + (y - z) := fun x y z => by ring
    rw [e _ (∑ n ∈ Finset.range (P.natDegree + 1),
        (ex a P).coeff n * (n.choose k : matrices_over_subring p) * (b - a) ^ (n - k) *
          l ((ex a P).coeff n * (n.choose k : matrices_over_subring p) * (b - a) ^ (n - k)))]
    calc _ ≤ ‖(p : matrices_over_subring p)‖ * Real.exp (Real.log ‖(ex a P).coeff n0‖ + n0 * s - k * s) :=
          (matrix_norm_add_le_max _ _).trans (max_le h1 h2)
      _ = _ := by
          rw [show Real.log ‖(p : matrices_over_subring p)‖ + (Real.log ‖(ex a P).coeff n0‖ + n0 * s) - k * s =
            Real.log ‖(p : matrices_over_subring p)‖ + (Real.log ‖(ex a P).coeff n0‖ + n0 * s - k * s) by ring,
            Real.exp_add, Real.exp_log (norm_pos_iff.mpr hp)]
  rw [center_difference_mul_derivative]
  calc _ ≤ mk (Real.log ‖(p : matrices_over_subring p)‖ + (Real.log ‖(ex a P).coeff n0‖ + n0 * s)) 0 :=
        gauss_polynomial_bound a b s _ hb _ _ hlo_101
    _ = mk (Real.log ‖(p : matrices_over_subring p)‖) 0 * mk (Real.log ‖(ex a P).coeff n0‖ + n0 * s) 0 :=
        (horizontal_mul_horizontal _ _).symm
    _ ≤ _ := mul_le_mul' (gauss_prime_lower_bound a s) (gauss_value_polynomial_bound a s P n0 (mem_support_iff.mp form_nonneg_of_mem))

theorem coordinate_derivative_change_center (p : ℕ) [Fact p.Prime] (l : matrices_over_subring p → matrices_over_subring p) (hl : is_continuous_matrix_operator p l) (a b : matrices_over_subring p) (s : ℝ)
    (hb : ‖b - a‖ ≤ Real.exp s) (g : assemble_coefficient_data p) :
    aeval_preserves_congruence a true s 0 (det_linear_evaluations_eq_det_mul_det l b g - det_linear_evaluations_eq_det_mul_det l a g - algebraMap (matrices_over_subring p) (assemble_coefficient_data p) ((b - a) * l (b - a)) * padic_field_derivation p g) ≤
      aeval_preserves_congruence a true s 0 (p : assemble_coefficient_data p) * aeval_preserves_congruence a true s 0 g := by
  by_cases hba : b = a
  · subst hba
    simp
  have hQ : algebraMap (matrices_over_subring p)[X] (assemble_coefficient_data p) g.denom ≠ 0 :=
    (map_ne_zero_iff _ (IsFractionRing.injective (matrices_over_subring p)[X] (assemble_coefficient_data p))).mpr g.denom_ne_zero
  have hg : g = algebraMap (matrices_over_subring p)[X] (assemble_coefficient_data p) g.num / algebraMap (matrices_over_subring p)[X] (assemble_coefficient_data p) g.denom :=
    (RatFunc.num_div_denom g).symm
  have hD : ∀ P : (matrices_over_subring p)[X], padic_field_derivation p (algebraMap (matrices_over_subring p)[X] (assemble_coefficient_data p) P) =
      algebraMap (matrices_over_subring p)[X] (assemble_coefficient_data p) (derivative P) := (Classical.choose_spec (derivative_algebra_map p)).2
  have h_loc_4856 : ∀ x : matrices_over_subring p, algebraMap (matrices_over_subring p)[X] (assemble_coefficient_data p) (C x) = algebraMap (matrices_over_subring p) (assemble_coefficient_data p) x :=
    fun x => by
      rw [IsScalarTower.algebraMap_apply (matrices_over_subring p) (matrices_over_subring p)[X] (assemble_coefficient_data p), Polynomial.algebraMap_eq]
  have h_loc_2606 : padic_field_derivation p g = (algebraMap (matrices_over_subring p)[X] (assemble_coefficient_data p) g.denom *
      algebraMap (matrices_over_subring p)[X] (assemble_coefficient_data p) (derivative g.num) - algebraMap (matrices_over_subring p)[X] (assemble_coefficient_data p) g.num *
      algebraMap (matrices_over_subring p)[X] (assemble_coefficient_data p) (derivative g.denom)) /
        algebraMap (matrices_over_subring p)[X] (assemble_coefficient_data p) g.denom ^ 2 := by
    conv_lhs => rw [hg]
    rw [Derivation.leibniz_div, hD, hD, smul_eq_mul, smul_eq_mul, smul_eq_mul]
    field_simp
  have key : det_linear_evaluations_eq_det_mul_det l b g - det_linear_evaluations_eq_det_mul_det l a g - algebraMap (matrices_over_subring p) (assemble_coefficient_data p) ((b - a) * l (b - a)) * padic_field_derivation p g =
      (algebraMap (matrices_over_subring p)[X] (assemble_coefficient_data p) g.denom * algebraMap (matrices_over_subring p)[X] (assemble_coefficient_data p)
        (transform_local_polynomial l b g.num - transform_local_polynomial l a g.num - C ((b - a) * l (b - a)) * derivative g.num) -
        algebraMap (matrices_over_subring p)[X] (assemble_coefficient_data p) g.num * algebraMap (matrices_over_subring p)[X] (assemble_coefficient_data p)
        (transform_local_polynomial l b g.denom - transform_local_polynomial l a g.denom - C ((b - a) * l (b - a)) * derivative g.denom)) /
        algebraMap (matrices_over_subring p)[X] (assemble_coefficient_data p) g.denom ^ 2 := by
    unfold det_linear_evaluations_eq_det_mul_det
    rw [h_loc_2606]
    simp only [map_sub, map_mul, h_loc_4856]
    ring
  set v := aeval_preserves_congruence a true s 0
  have hA : v (algebraMap (matrices_over_subring p)[X] (assemble_coefficient_data p) g.denom) ≠ 0 := (Valuation.ne_zero_iff v).mpr hQ
  have hnum : v (algebraMap (matrices_over_subring p)[X] (assemble_coefficient_data p) g.denom * algebraMap (matrices_over_subring p)[X] (assemble_coefficient_data p)
        (transform_local_polynomial l b g.num - transform_local_polynomial l a g.num - C ((b - a) * l (b - a)) * derivative g.num) -
        algebraMap (matrices_over_subring p)[X] (assemble_coefficient_data p) g.num * algebraMap (matrices_over_subring p)[X] (assemble_coefficient_data p)
        (transform_local_polynomial l b g.denom - transform_local_polynomial l a g.denom - C ((b - a) * l (b - a)) * derivative g.denom)) ≤
      v (p : assemble_coefficient_data p) * v (algebraMap (matrices_over_subring p)[X] (assemble_coefficient_data p) g.num) *
        v (algebraMap (matrices_over_subring p)[X] (assemble_coefficient_data p) g.denom) := by
    refine (Valuation.map_sub v _ _).trans (max_le ?_ ?_)
    · rw [Valuation.map_mul]
      calc _ ≤ v (algebraMap (matrices_over_subring p)[X] (assemble_coefficient_data p) g.denom) *
            (v (p : assemble_coefficient_data p) * v (algebraMap (matrices_over_subring p)[X] (assemble_coefficient_data p) g.num)) :=
            mul_le_mul' le_rfl (gauss_bound_operator_image l hl a b s hb hba g.num)
        _ = _ := by rw [mul_comm]
    · rw [Valuation.map_mul]
      calc _ ≤ v (algebraMap (matrices_over_subring p)[X] (assemble_coefficient_data p) g.num) *
            (v (p : assemble_coefficient_data p) * v (algebraMap (matrices_over_subring p)[X] (assemble_coefficient_data p) g.denom)) :=
            mul_le_mul' le_rfl (gauss_bound_operator_image l hl a b s hb hba g.denom)
        _ = _ := by rw [mul_left_comm, mul_assoc]
  rw [key]
  conv_rhs => rw [hg]
  rw [map_div₀, map_div₀, map_pow, div_eq_mul_inv, div_eq_mul_inv]
  calc _ ≤ v (p : assemble_coefficient_data p) * v (algebraMap (matrices_over_subring p)[X] (assemble_coefficient_data p) g.num) *
        v (algebraMap (matrices_over_subring p)[X] (assemble_coefficient_data p) g.denom) * (v (algebraMap (matrices_over_subring p)[X] (assemble_coefficient_data p) g.denom) ^ 2)⁻¹ :=
        mul_le_mul' hnum le_rfl
    _ = _ := by
      rw [pow_two, mul_inv_rev, ← mul_assoc, mul_assoc _ (v (algebraMap (matrices_over_subring p)[X] (assemble_coefficient_data p) g.denom)),
        mul_inv_cancel₀ hA, mul_one, mul_assoc]

def binary_form_eq_sum_monomials {p : ℕ} [Fact p.Prime] (s : ℝ) (x : matrices_over_subring p) : matrices_over_subring p :=
  Classical.epsilon fun y => ‖y - x‖ < Real.exp s

abbrev padic_neighborhood {p : ℕ} [Fact p.Prime] (a : matrices_over_subring p) (s : ℝ) : Type :=
  Option {x : matrices_over_subring p // ‖x - a‖ ≤ Real.exp s ∧ binary_form_eq_sum_monomials s x = x}

def finite_matrix_transform {p : ℕ} [Fact p.Prime] (Z : Finset (matrices_over_subring p)) (s : ℝ) (x : matrices_over_subring p) : matrices_over_subring p :=
  if ∃ y ∈ Z, ‖y - x‖ < Real.exp s then Classical.epsilon fun y => y ∈ Z ∧ ‖y - x‖ < Real.exp s
  else x

def extend_on_option {p : ℕ} [Fact p.Prime] (Z : Finset (matrices_over_subring p)) (a : matrices_over_subring p) (s : ℝ) : padic_neighborhood a s → matrices_over_subring p
  | none => a
  | some x => finite_matrix_transform Z s x.1

def directional_order {p : ℕ} [Fact p.Prime] {a : matrices_over_subring p} {s : ℝ} : padic_neighborhood a s → ℤ
  | none => 1
  | some _ => -1

theorem mk_mul_mk_4 (x y : ℝ) (k j : ℤ) : mk x k * mk y j = mk (x + y) (k + j) := by
  unfold mk; rw [← WithZero.coe_mul, ← ofAdd_add]; rfl

theorem inv_mk_2 (x : ℝ) (k : ℤ) : (mk x k)⁻¹ = mk (-x) (-k) := by
  unfold mk; rw [← WithZero.coe_inv, ← ofAdd_neg]; rfl

theorem first_coordinate_mk (x : ℝ) (k : ℤ) : eta_100 (mk x k) = x := by
  simp [eta_100, mk]

theorem order_mk_eq_neg_snd (x : ℝ) (k : ℤ) : sum_109 (mk x k) = -k := by
  simp [sum_109, mk]

theorem ratio_coordinate_zero : eta_100 0 = 0 := by simp [eta_100]

theorem order_zero_1 : sum_109 0 = 0 := by simp [sum_109]

theorem exists_mk_of_ne_zero (γ : Γ) (h : γ ≠ 0) : ∃ x k, γ = mk x k := by
  obtain ⟨m, rfl⟩ := WithZero.ne_zero_iff_exists.mp h
  exact ⟨(ofLex (Multiplicative.toAdd m)).1, (ofLex (Multiplicative.toAdd m)).2, by simp [mk]⟩

theorem mk_le_mk_iff_1 (x y : ℝ) (k j : ℤ) :
    mk x k ≤ mk y j ↔ x < y ∨ x = y ∧ k ≤ j := by
  unfold mk; rw [WithZero.coe_le_coe, Multiplicative.ofAdd_le]; exact Prod.Lex.toLex_le_toLex

theorem one_eq_mk_zero_1 : (1 : Γ) = mk 0 0 := rfl

theorem log_value_div_6 (γ δ : Γ) (hγ : γ ≠ 0) (hδ : δ ≠ 0) :
    eta_100 (γ / δ) = eta_100 γ - eta_100 δ := by
  obtain ⟨x, k, rfl⟩ := exists_mk_of_ne_zero γ hγ
  obtain ⟨y, j, rfl⟩ := exists_mk_of_ne_zero δ hδ
  rw [div_eq_mul_inv, inv_mk_2, mk_mul_mk_4]
  simp only [first_coordinate_mk]; ring

theorem order_div_2 (γ δ : Γ) (hγ : γ ≠ 0) (hδ : δ ≠ 0) :
    sum_109 (γ / δ) = sum_109 γ - sum_109 δ := by
  obtain ⟨x, k, rfl⟩ := exists_mk_of_ne_zero γ hγ
  obtain ⟨y, j, rfl⟩ := exists_mk_of_ne_zero δ hδ
  rw [div_eq_mul_inv, inv_mk_2, mk_mul_mk_4]
  simp only [order_mk_eq_neg_snd]; ring

theorem ratfunc_valuation_num_denom {p : ℕ} [Fact p.Prime] (v : Valuation (assemble_coefficient_data p) Γ) (g : assemble_coefficient_data p)
    (hg : g ≠ 0) :
    v g = v (algebraMap (matrices_over_subring p)[X] (assemble_coefficient_data p) g.num) / v (algebraMap (matrices_over_subring p)[X] (assemble_coefficient_data p) g.denom) ∧
    v (algebraMap (matrices_over_subring p)[X] (assemble_coefficient_data p) g.num) ≠ 0 ∧
    v (algebraMap (matrices_over_subring p)[X] (assemble_coefficient_data p) g.denom) ≠ 0 := by
  refine ⟨by rw [← map_div₀, RatFunc.num_div_denom], ?_, ?_⟩
  · rw [Valuation.ne_zero_iff, Ne, map_eq_zero_iff _ (RatFunc.algebraMap_injective _),
      RatFunc.num_eq_zero_iff]
    exact hg
  · rw [Valuation.ne_zero_iff, Ne, map_eq_zero_iff _ (RatFunc.algebraMap_injective _)]
    exact RatFunc.denom_ne_zero g

theorem log_valuation_ext {p : ℕ} [Fact p.Prime] (v w : Valuation (assemble_coefficient_data p) Γ)
    (h : ∀ P, eta_100 (v (algebraMap (matrices_over_subring p)[X] (assemble_coefficient_data p) P)) = eta_100 (w (algebraMap (matrices_over_subring p)[X] (assemble_coefficient_data p) P)))
    (g : assemble_coefficient_data p) : eta_100 (v g) = eta_100 (w g) := by
  by_cases hg : g = 0
  · simp [hg]
  obtain ⟨wed_100, hv1, polynomial_span_condition_holds⟩ := ratfunc_valuation_num_denom v g hg
  obtain ⟨hw, hw1, exists_norm_reduction⟩ := ratfunc_valuation_num_denom w g hg
  rw [wed_100, hw, log_value_div_6 _ _ hv1 polynomial_span_condition_holds, log_value_div_6 _ _ hw1 exists_norm_reduction, h, h]

theorem order_zero_of_polynomial_order_zero {p : ℕ} [Fact p.Prime] (v : Valuation (assemble_coefficient_data p) Γ)
    (h : ∀ P, sum_109 (v (algebraMap (matrices_over_subring p)[X] (assemble_coefficient_data p) P)) = 0) (g : assemble_coefficient_data p) : sum_109 (v g) = 0 := by
  by_cases hg : g = 0
  · simp [hg, order_zero_1]
  obtain ⟨wed_100, hv1, polynomial_span_condition_holds⟩ := ratfunc_valuation_num_denom v g hg
  rw [wed_100, order_div_2 _ _ hv1 polynomial_span_condition_holds, h, h, sub_zero]

theorem polynomial_valuation_eq_exponent {p : ℕ} [Fact p.Prime] (a : matrices_over_subring p) (t : Bool) (s : ℝ) (k : ℤ)
    (P : (matrices_over_subring p)[X]) : aeval_preserves_congruence a t s k (algebraMap (matrices_over_subring p)[X] (assemble_coefficient_data p) P) = exists_uniform_exponent_for_matrix_coefficients a t s k P := by
  unfold aeval_preserves_congruence; exact Classical.choose_spec (coefficient_specialization_eq p a t s k) P

theorem translation_eq_taylor {p : ℕ} [Fact p.Prime] (a : matrices_over_subring p) (P : (matrices_over_subring p)[X]) :
    ex a P = taylor a P := by
  rw [taylor_apply]; rfl

theorem expansion_nonzero_of_nonzero {p : ℕ} [Fact p.Prime] (a : matrices_over_subring p) (P : (matrices_over_subring p)[X]) (h : P ≠ 0) :
    ex a P ≠ 0 := by
  rw [translation_eq_taylor, Ne, taylor_eq_zero]; exact h

theorem polynomial_value_zero {p : ℕ} [Fact p.Prime] (a : matrices_over_subring p) (t : Bool) (s : ℝ) (k : ℤ) :
    exists_uniform_exponent_for_matrix_coefficients a t s k (0 : (matrices_over_subring p)[X]) = 0 := by
  simp only [exists_uniform_exponent_for_matrix_coefficients, ex, zero_comp, support_zero, Finset.sup_empty]; rfl

theorem valuation_eq_dominant_term {p : ℕ} [Fact p.Prime] (a : matrices_over_subring p) (s : ℝ) (k : ℤ)
    (P : (matrices_over_subring p)[X]) (h : P ≠ 0) : ∃ n ∈ (ex a P).support,
      exists_uniform_exponent_for_matrix_coefficients a true s k P = mk (Real.log ‖(ex a P).coeff n‖ + (n : ℝ) * s) (k * (n : ℤ)) := by
  unfold exists_uniform_exponent_for_matrix_coefficients
  exact Finset.exists_mem_eq_sup _ (nonempty_support_iff.mpr (expansion_nonzero_of_nonzero a P h)) _

theorem weighted_term_le_local_value {p : ℕ} [Fact p.Prime] (a : matrices_over_subring p) (s : ℝ) (k : ℤ) (P : (matrices_over_subring p)[X])
    (n : ℕ) (hn : n ∈ (ex a P).support) :
    mk (Real.log ‖(ex a P).coeff n‖ + (n : ℝ) * s) (k * (n : ℤ)) ≤ exists_uniform_exponent_for_matrix_coefficients a true s k P := by
  unfold exists_uniform_exponent_for_matrix_coefficients
  exact Finset.le_sup (f := fun n : ℕ =>
    mk ((if true then Real.log ‖(ex a P).coeff n‖ else 0) + (n : ℝ) * s) (k * (n : ℤ))) hn

theorem log_term_le_log_local_value {p : ℕ} [Fact p.Prime] (a : matrices_over_subring p) (s : ℝ) (k : ℤ) (P : (matrices_over_subring p)[X])
    (n : ℕ) (hn : n ∈ (ex a P).support) :
    Real.log ‖(ex a P).coeff n‖ + n * s ≤ eta_100 (exists_uniform_exponent_for_matrix_coefficients a true s k P) := by
  have hP : P ≠ 0 := by
    rintro rfl; simp [ex] at hn
  obtain ⟨m, -, he⟩ := valuation_eq_dominant_term a s k P hP
  have hle := weighted_term_le_local_value a s k P n hn
  rw [he] at hle ⊢
  rw [first_coordinate_mk]
  rcases (mk_le_mk_iff_1 _ _ _ _).mp hle with h | ⟨h, -⟩
  · exact h.le
  · exact h.le

theorem taylor_log_coeff_bound {p : ℕ} [Fact p.Prime] (Q : (matrices_over_subring p)[X]) (t : matrices_over_subring p) (s M : ℝ)
    (ht : ‖t‖ ≤ Real.exp s) (hM : ∀ m, Q.coeff m ≠ 0 → Real.log ‖Q.coeff m‖ + m * s ≤ M)
    (n : ℕ) (hn : (taylor t Q).coeff n ≠ 0) : Real.log ‖(taylor t Q).coeff n‖ + n * s ≤ M := by
  have key : ‖(taylor t Q).coeff n‖ ≤ Real.exp (M - n * s) := by
    rw [taylor_coeff, eval_eq_sum_range]
    refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (Real.exp_pos _).le ?_
    intro i _
    rw [hasseDeriv_coeff, norm_mul, norm_mul, norm_pow]
    by_cases hq : Q.coeff (i + n) = 0
    · rw [hq, norm_zero, mul_zero, zero_mul]; exact (Real.exp_pos _).le
    have h1 := hM _ hq
    have hc : ‖(((i + n).choose n : ℕ) : matrices_over_subring p)‖ ≤ 1 :=
      IsUltrametricDist.norm_natCast_le_one (matrices_over_subring p) _
    have hq' : ‖Q.coeff (i + n)‖ ≤ Real.exp (M - ((i + n : ℕ) : ℝ) * s) := by
      rw [← Real.exp_log (norm_pos_iff.mpr hq)]; exact Real.exp_le_exp.mpr (by linarith)
    have ht' : ‖t‖ ^ i ≤ Real.exp (i * s) := by
      rw [Real.exp_nat_mul]; exact pow_le_pow_left₀ (norm_nonneg _) ht i
    calc ‖(((i + n).choose n : ℕ) : matrices_over_subring p)‖ * ‖Q.coeff (i + n)‖ * ‖t‖ ^ i
        ≤ 1 * Real.exp (M - ((i + n : ℕ) : ℝ) * s) * Real.exp (i * s) := by gcongr
      _ = Real.exp (M - n * s) := by
        rw [one_mul, ← Real.exp_add]; congr 1; push_cast; ring
  have hpos : 0 < ‖(taylor t Q).coeff n‖ := norm_pos_iff.mpr hn
  have h2 := Real.log_le_log hpos key
  rw [Real.log_exp] at h2; linarith

theorem log_gauss_change_center {p : ℕ} [Fact p.Prime] (a b : matrices_over_subring p) (s : ℝ) (k : ℤ)
    (hb : ‖b - a‖ ≤ Real.exp s) (P : (matrices_over_subring p)[X]) :
    eta_100 (exists_uniform_exponent_for_matrix_coefficients b true s k P) = eta_100 (exists_uniform_exponent_for_matrix_coefficients a true s 0 P) := by
  by_cases hP : P = 0
  · subst hP; rw [polynomial_value_zero, polynomial_value_zero]
  have gen : ∀ (c d : matrices_over_subring p) (shifted_commutator_sandwich_eq_zero mul_106 : ℤ), ‖d - c‖ ≤ Real.exp s →
      eta_100 (exists_uniform_exponent_for_matrix_coefficients d true s shifted_commutator_sandwich_eq_zero P) ≤ eta_100 (exists_uniform_exponent_for_matrix_coefficients c true s mul_106 P) := by
    intro c d shifted_commutator_sandwich_eq_zero mul_106 hcd
    obtain ⟨n, hn, he⟩ := valuation_eq_dominant_term d s shifted_commutator_sandwich_eq_zero P hP
    have hex : ex d P = taylor (d - c) (ex c P) := by
      rw [translation_eq_taylor, translation_eq_taylor, taylor_taylor, sub_add_cancel]
    rw [he, first_coordinate_mk]
    rw [hex] at hn ⊢
    exact taylor_log_coeff_bound (ex c P) (d - c) s _ hcd
      (fun m hm => log_term_le_log_local_value c s mul_106 P m (mem_support_iff.mpr hm)) n
      (mem_support_iff.mp hn)
  exact le_antisymm (gen a b k 0 hb) (gen b a 0 k (by rwa [norm_sub_rev]))

theorem algebra_map_eq_map_constant {p : ℕ} [Fact p.Prime] (x : matrices_over_subring p) :
    algebraMap (matrices_over_subring p) (assemble_coefficient_data p) x = algebraMap (matrices_over_subring p)[X] (assemble_coefficient_data p) (C x) := by
  rw [IsScalarTower.algebraMap_apply (matrices_over_subring p) (matrices_over_subring p)[X] (assemble_coefficient_data p)]; rfl

theorem local_value_constant {p : ℕ} [Fact p.Prime] (a : matrices_over_subring p) (s : ℝ) (k : ℤ) (x : matrices_over_subring p)
    (hx : x ≠ 0) : exists_uniform_exponent_for_matrix_coefficients a true s k (C x) = mk (Real.log ‖x‖) 0 := by
  unfold exists_uniform_exponent_for_matrix_coefficients ex; rw [C_comp, support_C hx, Finset.sup_singleton]
  simp

theorem valuation_scalar_eq_mk {p : ℕ} [Fact p.Prime] (b : matrices_over_subring p) (s : ℝ) (k : ℤ) (x : matrices_over_subring p)
    (hx : x ≠ 0) : aeval_preserves_congruence b true s k (algebraMap (matrices_over_subring p) (assemble_coefficient_data p) x) = mk (Real.log ‖x‖) 0 := by
  rw [algebra_map_eq_map_constant, polynomial_valuation_eq_exponent, local_value_constant _ _ _ _ hx]

theorem order_constant_eq_zero_1 {p : ℕ} [Fact p.Prime] (b : matrices_over_subring p) (s : ℝ) (k : ℤ) (x : matrices_over_subring p) :
    sum_109 (aeval_preserves_congruence b true s k (algebraMap (matrices_over_subring p) (assemble_coefficient_data p) x)) = 0 := by
  by_cases hx : x = 0
  · rw [hx, map_zero, map_zero, order_zero_1]
  rw [valuation_scalar_eq_mk _ _ _ _ hx, order_mk_eq_neg_snd]; rfl

theorem gauss_prime_lt_one {p : ℕ} [Fact p.Prime] (a : matrices_over_subring p) (s : ℝ) :
    aeval_preserves_congruence a true s 0 (p : assemble_coefficient_data p) < 1 := by
  have hp0 : (p : matrices_over_subring p) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  have hn : ‖(p : matrices_over_subring p)‖ = ‖(p : ℚ_[p])‖ := by
    rw [← map_natCast (algebraMap ℚ_[p] (PadicAlgCl p)) p]; exact PadicAlgCl.norm_extends p _
  have exh_100 : Real.log ‖(p : matrices_over_subring p)‖ < 0 :=
    Real.log_neg (norm_pos_iff.mpr hp0) (hn ▸ Padic.norm_p_lt_one)
  rw [← map_natCast (algebraMap (matrices_over_subring p) (assemble_coefficient_data p)) p, valuation_scalar_eq_mk _ _ _ _ hp0,
    one_eq_mk_zero_1, lt_iff_not_ge, mk_le_mk_iff_1]
  rintro (h | ⟨h, -⟩) <;> linarith

theorem gauss_order_eq_zero {p : ℕ} [Fact p.Prime] (a : matrices_over_subring p) (s : ℝ) (g : assemble_coefficient_data p) :
    sum_109 (aeval_preserves_congruence a true s 0 g) = 0 := by
  refine order_zero_of_polynomial_order_zero _ (fun P => ?_) g
  rw [polynomial_valuation_eq_exponent]
  by_cases hP : P = 0
  · rw [hP, polynomial_value_zero, order_zero_1]
  obtain ⟨n, -, he⟩ := valuation_eq_dominant_term a s 0 P hP
  rw [he, order_mk_eq_neg_snd]; simp

theorem gauss_value_change_center {p : ℕ} [Fact p.Prime] (a ρ : matrices_over_subring p) (s : ℝ) (hρ : ρ ≠ 0)
    (h_le_6177 : Real.log ‖ρ‖ = s) (P : (matrices_over_subring p)[X]) : ∃ x : matrices_over_subring p,
      aeval_preserves_congruence a true s 0 (algebraMap (matrices_over_subring p)[X] (assemble_coefficient_data p) P) =
        aeval_preserves_congruence a true s 0 (algebraMap (matrices_over_subring p) (assemble_coefficient_data p) x) := by
  by_cases hP : P = 0
  · exact ⟨0, by simp [hP]⟩
  obtain ⟨n, hn, he⟩ := valuation_eq_dominant_term a s 0 P hP
  have hc := mem_support_iff.mp hn
  refine ⟨(ex a P).coeff n * ρ ^ n, ?_⟩
  rw [polynomial_valuation_eq_exponent, he, valuation_scalar_eq_mk _ _ _ _ (mul_ne_zero hc (pow_ne_zero _ hρ)),
    norm_mul, norm_pow, Real.log_mul (norm_ne_zero_iff.mpr hc)
      (pow_ne_zero _ (norm_ne_zero_iff.mpr hρ)), Real.log_pow, h_le_6177]
  simp

theorem gauss_algebra_map_constant {p : ℕ} [Fact p.Prime] (a ρ : matrices_over_subring p) (s : ℝ) (hρ : ρ ≠ 0)
    (h_le_6177 : Real.log ‖ρ‖ = s) (g : assemble_coefficient_data p) :
    ∃ x : matrices_over_subring p, aeval_preserves_congruence a true s 0 g = aeval_preserves_congruence a true s 0 (algebraMap (matrices_over_subring p) (assemble_coefficient_data p) x) := by
  by_cases hg : g = 0
  · exact ⟨0, by simp [hg]⟩
  obtain ⟨wed_100, -, -⟩ := ratfunc_valuation_num_denom (aeval_preserves_congruence a true s 0) g hg
  obtain ⟨x, hx⟩ := gauss_value_change_center a ρ s hρ h_le_6177 g.num
  obtain ⟨y, hy⟩ := gauss_value_change_center a ρ s hρ h_le_6177 g.denom
  exact ⟨x / y, by rw [wed_100, hx, hy, ← map_div₀ (aeval_preserves_congruence a true s 0),
    ← map_div₀ (algebraMap (matrices_over_subring p) (assemble_coefficient_data p))]⟩

theorem direction_center_distance_bound {p : ℕ} [Fact p.Prime] (Z : Finset (matrices_over_subring p)) (a : matrices_over_subring p) (s : ℝ)
    (d : padic_neighborhood a s) : ‖extend_on_option Z a s d - a‖ ≤ Real.exp s := by
  rcases d with _ | ⟨x, hx, -⟩
  · simp [extend_on_option, (Real.exp_pos s).le]
  · simp only [extend_on_option, finite_matrix_transform]
    split_ifs with h
    · have he := Classical.epsilon_spec (p := fun y => y ∈ Z ∧ ‖y - x‖ < Real.exp s) h
      calc ‖Classical.epsilon (fun y => y ∈ Z ∧ ‖y - x‖ < Real.exp s) - a‖
          = ‖(Classical.epsilon (fun y => y ∈ Z ∧ ‖y - x‖ < Real.exp s) - x) + (x - a)‖ := by
            rw [sub_add_sub_cancel]
        _ ≤ max _ _ := IsUltrametricDist.norm_add_le_max _ _
        _ ≤ Real.exp s := max_le he.2.le hx
    · exact hx

theorem gauss_aeval_eq_sup {p : ℕ} [Fact p.Prime] (a ρ : matrices_over_subring p) (s : ℝ) (hρ : ρ ≠ 0)
    (h_le_6177 : Real.log ‖ρ‖ = s) :
    ∃ σ : assemble_coefficient_data p, (∀ P : (matrices_over_subring p)[X], aeval_preserves_congruence a true s 0 (Polynomial.aeval σ P) =
        P.support.sup fun n => aeval_preserves_congruence a true s 0 (algebraMap (matrices_over_subring p) (assemble_coefficient_data p) (P.coeff n))) ∧
      ∀ g, g ≠ 0 → ∃ P Q : (matrices_over_subring p)[X], aeval_preserves_congruence a true s 0
        (g - Polynomial.aeval σ P / Polynomial.aeval σ Q) < aeval_preserves_congruence a true s 0 g := by
  have hA : ∀ P : (matrices_over_subring p)[X],
      Polynomial.aeval (algebraMap (matrices_over_subring p)[X] (assemble_coefficient_data p) (C ρ⁻¹ * (X - C a))) P =
        algebraMap (matrices_over_subring p)[X] (assemble_coefficient_data p) (P.comp (C ρ⁻¹ * (X - C a))) := fun P => by
    rw [Polynomial.aeval_algebraMap_apply, ← comp_eq_aeval]
  refine ⟨algebraMap (matrices_over_subring p)[X] (assemble_coefficient_data p) (C ρ⁻¹ * (X - C a)), fun P => ?_, fun g hg => ?_⟩
  · rw [hA, polynomial_valuation_eq_exponent]
    have hex : ex a (P.comp (C ρ⁻¹ * (X - C a))) = P.comp (C ρ⁻¹ * X) := by
      unfold ex
      rw [comp_assoc, mul_comp, C_comp, sub_comp, X_comp, C_comp, add_sub_cancel_right]
    unfold exists_uniform_exponent_for_matrix_coefficients; rw [hex]
    have hsupp : (P.comp (C ρ⁻¹ * X)).support = P.support := by
      ext n; simp [mem_support_iff, hρ]
    rw [hsupp]
    refine Finset.sup_congr rfl fun n hn => ?_
    have hc := mem_support_iff.mp hn
    rw [valuation_scalar_eq_mk _ _ _ _ hc, comp_C_mul_X_coeff, norm_mul, norm_pow, norm_inv,
      Real.log_mul (norm_ne_zero_iff.mpr hc)
        (pow_ne_zero _ (inv_ne_zero (norm_ne_zero_iff.mpr hρ))),
      Real.log_pow, Real.log_inv, h_le_6177]
    simp only [ite_true]
    congr 1
    · ring
    · simp
  · refine ⟨g.num.comp (C a + C ρ * X), g.denom.comp (C a + C ρ * X), ?_⟩
    have hX : (C a + C ρ * X).comp (C ρ⁻¹ * (X - C a)) = (X : (matrices_over_subring p)[X]) := by
      rw [add_comp, mul_comp, C_comp, C_comp, X_comp, ← mul_assoc, ← C_mul,
        mul_inv_cancel₀ hρ, C_1, one_mul, add_sub_cancel]
    rw [hA, hA, comp_assoc, comp_assoc, hX, comp_X, comp_X, RatFunc.num_div_denom, sub_self,
      map_zero]
    exact zero_lt_iff.mpr ((Valuation.ne_zero_iff _).mpr hg)

theorem polynomial_mem_adjoin_x {p : ℕ} [Fact p.Prime] (Q : (matrices_over_subring p)[X]) :
    algebraMap (matrices_over_subring p)[X] (assemble_coefficient_data p) Q ∈ Algebra.adjoin (matrices_over_subring p) {(RatFunc.X : assemble_coefficient_data p)} := by
  rw [Algebra.adjoin_singleton_eq_range_aeval]
  exact ⟨Q, by change aeval _ Q = _; rw [← RatFunc.algebraMap_X, Polynomial.aeval_algebraMap_apply,
    aeval_X_left_apply]⟩

theorem exists_polynomial_representative {p : ℕ} [Fact p.Prime] (g : assemble_coefficient_data p)
    (hg : g ∈ Algebra.adjoin (matrices_over_subring p) {(RatFunc.X : assemble_coefficient_data p)}) :
    ∃ P : (matrices_over_subring p)[X], g = algebraMap (matrices_over_subring p)[X] (assemble_coefficient_data p) P := by
  rw [Algebra.adjoin_singleton_eq_range_aeval] at hg
  obtain ⟨P, rfl⟩ := hg
  exact ⟨P, by change aeval _ P = _; rw [← RatFunc.algebraMap_X, Polynomial.aeval_algebraMap_apply,
    aeval_X_left_apply]⟩

theorem derivation_map_eq_map_derivative {p : ℕ} [Fact p.Prime] (P : (matrices_over_subring p)[X]) :
    padic_field_derivation p (algebraMap (matrices_over_subring p)[X] (assemble_coefficient_data p) P) = algebraMap (matrices_over_subring p)[X] (assemble_coefficient_data p) (derivative P) := by
  unfold padic_field_derivation; exact (Classical.choose_spec (derivative_algebra_map p)).2 P

theorem coordinate_derivative_mem_subalgebra {p : ℕ} [Fact p.Prime] (l : matrices_over_subring p → matrices_over_subring p) (s : ℝ) :
    ∀ g ∈ Algebra.adjoin (matrices_over_subring p) {(RatFunc.X : assemble_coefficient_data p)},
      padic_field_derivation p g ∈ Algebra.adjoin (matrices_over_subring p) {(RatFunc.X : assemble_coefficient_data p)} ∧
      (∀ b, det_linear_evaluations_eq_det_mul_det l b g ∈ Algebra.adjoin (matrices_over_subring p) {(RatFunc.X : assemble_coefficient_data p)}) ∧
      ∀ b, 0 ≤ sum_109 (aeval_preserves_congruence b true s (-1) g) := by
  intro g hg
  obtain ⟨P, rfl⟩ := exists_polynomial_representative g hg
  refine ⟨?_, fun b => ?_, fun b => ?_⟩
  · rw [derivation_map_eq_map_derivative]; exact polynomial_mem_adjoin_x _
  · unfold det_linear_evaluations_eq_det_mul_det
    rw [RatFunc.num_algebraMap, RatFunc.denom_algebraMap, map_one, one_pow, div_one, one_mul]
    exact Subalgebra.sub_mem _ (polynomial_mem_adjoin_x _)
      (Subalgebra.mul_mem _ (polynomial_mem_adjoin_x _) (polynomial_mem_adjoin_x _))
  · rw [polynomial_valuation_eq_exponent]
    by_cases hP : P = 0
    · rw [hP, polynomial_value_zero, order_zero_1]
    obtain ⟨n, -, he⟩ := valuation_eq_dominant_term b s (-1) P hP
    rw [he, order_mk_eq_neg_snd]; omega

theorem exists_congruent_matrix_approximation (p : ℕ) [Fact p.Prime] (l : matrices_over_subring p → matrices_over_subring p) (Z : Finset (matrices_over_subring p)) (a c : matrices_over_subring p) :
    (∀ d : padic_neighborhood a (Real.log ‖c‖), ‖extend_on_option Z a (Real.log ‖c‖) d - a‖ ≤ Real.exp (Real.log ‖c‖)) ∧
    aeval_preserves_congruence a true (Real.log ‖c‖) 0 (p : assemble_coefficient_data p) < 1 ∧
    (∀ g, sum_109 (aeval_preserves_congruence a true (Real.log ‖c‖) 0 g) = 0) ∧
    (∀ (b : matrices_over_subring p) (k : ℤ) (g : assemble_coefficient_data p), ‖b - a‖ ≤ Real.exp (Real.log ‖c‖) →
      eta_100 (aeval_preserves_congruence b true (Real.log ‖c‖) k g) = eta_100 (aeval_preserves_congruence a true (Real.log ‖c‖) 0 g)) ∧
    (∀ (b : matrices_over_subring p) (k : ℤ) (x : matrices_over_subring p), sum_109 (aeval_preserves_congruence b true (Real.log ‖c‖) k (algebraMap (matrices_over_subring p) (assemble_coefficient_data p) x)) = 0) ∧
    (∀ g, ∃ x : matrices_over_subring p, aeval_preserves_congruence a true (Real.log ‖c‖) 0 g =
      aeval_preserves_congruence a true (Real.log ‖c‖) 0 (algebraMap (matrices_over_subring p) (assemble_coefficient_data p) x)) ∧
    (∃ s : assemble_coefficient_data p, (∀ P : (matrices_over_subring p)[X], aeval_preserves_congruence a true (Real.log ‖c‖) 0 (Polynomial.aeval s P) =
        P.support.sup fun n => aeval_preserves_congruence a true (Real.log ‖c‖) 0 (algebraMap (matrices_over_subring p) (assemble_coefficient_data p) (P.coeff n))) ∧
      ∀ g, g ≠ 0 → ∃ P Q : (matrices_over_subring p)[X], aeval_preserves_congruence a true (Real.log ‖c‖) 0
        (g - Polynomial.aeval s P / Polynomial.aeval s Q) < aeval_preserves_congruence a true (Real.log ‖c‖) 0 g) ∧
    (∀ g ∈ Algebra.adjoin (matrices_over_subring p) {(RatFunc.X : assemble_coefficient_data p)},
      padic_field_derivation p g ∈ Algebra.adjoin (matrices_over_subring p) {(RatFunc.X : assemble_coefficient_data p)} ∧
      (∀ b, det_linear_evaluations_eq_det_mul_det l b g ∈ Algebra.adjoin (matrices_over_subring p) {(RatFunc.X : assemble_coefficient_data p)}) ∧
      ∀ b, 0 ≤ sum_109 (aeval_preserves_congruence b true (Real.log ‖c‖) (-1) g)) := by
  set s := Real.log ‖c‖ with hs
  obtain ⟨ρ, hρ, h_le_6177⟩ : ∃ ρ : matrices_over_subring p, ρ ≠ 0 ∧ Real.log ‖ρ‖ = s := by
    by_cases hc : c = 0
    · exact ⟨1, one_ne_zero, by simp [hs, hc]⟩
    · exact ⟨c, hc, rfl⟩
  refine ⟨fun d => direction_center_distance_bound Z a s d, gauss_prime_lt_one a s, fun g => gauss_order_eq_zero a s g,
    fun b k g hb => log_valuation_ext _ _ (fun P => ?_) g, fun b k x => order_constant_eq_zero_1 b s k x,
    fun g => gauss_algebra_map_constant a ρ s hρ h_le_6177 g, gauss_aeval_eq_sup a ρ s hρ h_le_6177,
    coordinate_derivative_mem_subalgebra l s⟩
  rw [polynomial_valuation_eq_exponent, polynomial_valuation_eq_exponent]; exact log_gauss_change_center a b s k hb P

theorem value_mk_mul (x y : ℝ) (k j : ℤ) : mk x k * mk y j = mk (x + y) (k + j) := rfl

theorem mk_inv_1 (x : ℝ) (k : ℤ) : (mk x k)⁻¹ = mk (-x) (-k) := rfl

theorem mk_zero_zero_3 : mk 0 0 = 1 := rfl

theorem lex_mk_ne_zero (x : ℝ) (k : ℤ) : mk x k ≠ 0 := WithZero.coe_ne_zero

theorem mk_le_mk_iff_3 {x y : ℝ} {k j : ℤ} : mk x k ≤ mk y j ↔ x < y ∨ x = y ∧ k ≤ j := by
  unfold mk
  rw [WithZero.coe_le_coe, Multiplicative.ofAdd_le, Prod.Lex.toLex_le_toLex]

theorem mk_lt_mk_iff_2 {x y : ℝ} {k j : ℤ} : mk x k < mk y j ↔ x < y ∨ x = y ∧ k < j := by
  unfold mk
  rw [WithZero.coe_lt_coe, Multiplicative.ofAdd_lt, Prod.Lex.toLex_lt_toLex]

theorem sum_compl_coordinates_mk (x : ℝ) (k : ℤ) : sum_109 (mk x k) = -k := by
  unfold sum_109; rw [dif_neg (lex_mk_ne_zero x k)]; rfl

theorem real_coord_mk (x : ℝ) (k : ℤ) : eta_100 (mk x k) = x := by
  unfold eta_100; rw [dif_neg (lex_mk_ne_zero x k)]; rfl

theorem exists_mk_of_ne_zero_1 {γ : Γ} (h : γ ≠ 0) : ∃ x k, γ = mk x k :=
  ⟨(ofLex (Multiplicative.toAdd (WithZero.unzero h))).1,
    (ofLex (Multiplicative.toAdd (WithZero.unzero h))).2, (WithZero.coe_unzero h).symm⟩

theorem zero_order_eq_zero : sum_109 (0 : Γ) = 0 := by
  unfold sum_109; simp

theorem sum_compl_coordinates_one_eq_zero : sum_109 (1 : Γ) = 0 := by
  rw [← mk_zero_zero_3, sum_compl_coordinates_mk]; rfl

theorem order_mul_15 {γ δ : Γ} (hγ : γ ≠ 0) (hδ : δ ≠ 0) : sum_109 (γ * δ) = sum_109 γ + sum_109 δ := by
  obtain ⟨x, k, rfl⟩ := exists_mk_of_ne_zero_1 hγ
  obtain ⟨y, j, rfl⟩ := exists_mk_of_ne_zero_1 hδ
  rw [value_mk_mul, sum_compl_coordinates_mk, sum_compl_coordinates_mk, sum_compl_coordinates_mk]; ring

theorem ratio_coordinate_mul {γ δ : Γ} (hγ : γ ≠ 0) (hδ : δ ≠ 0) : eta_100 (γ * δ) = eta_100 γ + eta_100 δ := by
  obtain ⟨x, k, rfl⟩ := exists_mk_of_ne_zero_1 hγ
  obtain ⟨y, j, rfl⟩ := exists_mk_of_ne_zero_1 hδ
  rw [value_mk_mul, real_coord_mk, real_coord_mk, real_coord_mk]

theorem order_inv (γ : Γ) : sum_109 γ⁻¹ = -sum_109 γ := by
  by_cases h : γ = 0
  · subst h; rw [inv_zero, zero_order_eq_zero]; rfl
  obtain ⟨x, k, rfl⟩ := exists_mk_of_ne_zero_1 h
  rw [mk_inv_1, sum_compl_coordinates_mk, sum_compl_coordinates_mk]

theorem reconstruct_from_coordinates {γ : Γ} (h : γ ≠ 0) : γ = mk (eta_100 γ) (-sum_109 γ) := by
  obtain ⟨x, k, rfl⟩ := exists_mk_of_ne_zero_1 h
  rw [real_coord_mk, sum_compl_coordinates_mk, neg_neg]

theorem gauss_value_constant_1 {p : ℕ} [Fact p.Prime] (b : matrices_over_subring p) (s : ℝ) (k : ℤ) {x : matrices_over_subring p}
    (hx : x ≠ 0) : exists_uniform_exponent_for_matrix_coefficients b true s k (C x) = mk (Real.log ‖x‖) 0 := by
  have h1 : ex b (C x) = C x := by simp [ex]
  unfold exists_uniform_exponent_for_matrix_coefficients; rw [h1, support_C hx, Finset.sup_singleton]; simp

theorem gauss_value_centered_variable {p : ℕ} [Fact p.Prime] (b : matrices_over_subring p) (s : ℝ) (k : ℤ) :
    exists_uniform_exponent_for_matrix_coefficients b true s k (X - C b) = mk s k := by
  have h1 : ex b (X - C b) = X := by simp [ex]
  unfold exists_uniform_exponent_for_matrix_coefficients; rw [h1, support_X, Finset.sup_singleton]; simp

def matrix_coefficient_data {p : ℕ} [Fact p.Prime] (α : matrices_over_subring p) : assemble_coefficient_data p :=
  algebraMap (matrices_over_subring p)[X] (assemble_coefficient_data p) (X - C α)

theorem directional_value_polynomial {p : ℕ} [Fact p.Prime] (b : matrices_over_subring p) (s : ℝ) (k : ℤ) (P : (matrices_over_subring p)[X]) :
    aeval_preserves_congruence b true s k (algebraMap (matrices_over_subring p)[X] (assemble_coefficient_data p) P) = exists_uniform_exponent_for_matrix_coefficients b true s k P :=
  Classical.choose_spec (coefficient_specialization_eq p b true s k) P

theorem constant_embedding_factorization {p : ℕ} [Fact p.Prime] (x : matrices_over_subring p) :
    algebraMap (matrices_over_subring p) (assemble_coefficient_data p) x = algebraMap (matrices_over_subring p)[X] (assemble_coefficient_data p) (C x) := by
  rw [IsScalarTower.algebraMap_apply (matrices_over_subring p) (matrices_over_subring p)[X] (assemble_coefficient_data p), Polynomial.algebraMap_eq]

theorem valuation_algebra_map_scalar {p : ℕ} [Fact p.Prime] (b : matrices_over_subring p) (s : ℝ) (k : ℤ) {x : matrices_over_subring p}
    (hx : x ≠ 0) : aeval_preserves_congruence b true s k (algebraMap (matrices_over_subring p) (assemble_coefficient_data p) x) = mk (Real.log ‖x‖) 0 := by
  rw [constant_embedding_factorization, directional_value_polynomial, gauss_value_constant_1 b s k hx]

theorem valuation_parameter {p : ℕ} [Fact p.Prime] (b : matrices_over_subring p) (s : ℝ) (k : ℤ) :
    aeval_preserves_congruence b true s k (matrix_coefficient_data b) = mk s k := by
  unfold matrix_coefficient_data; rw [directional_value_polynomial, gauss_value_centered_variable]

theorem order_constant {p : ℕ} [Fact p.Prime] (b : matrices_over_subring p) (s : ℝ) (k : ℤ) (x : matrices_over_subring p) :
    sum_109 (aeval_preserves_congruence b true s k (algebraMap (matrices_over_subring p) (assemble_coefficient_data p) x)) = 0 := by
  by_cases hx : x = 0
  · subst hx; rw [map_zero, map_zero, zero_order_eq_zero]
  rw [valuation_algebra_map_scalar b s k hx, sum_compl_coordinates_mk, neg_zero]

theorem coefficient_data_ne_zero {p : ℕ} [Fact p.Prime] (α : matrices_over_subring p) : matrix_coefficient_data α ≠ 0 :=
  RatFunc.algebraMap_ne_zero (X_sub_C_ne_zero α)

theorem linear_factor_change_of_center {p : ℕ} [Fact p.Prime] (b α : matrices_over_subring p) :
    matrix_coefficient_data α = matrix_coefficient_data b + algebraMap (matrices_over_subring p) (assemble_coefficient_data p) (b - α) := by
  unfold matrix_coefficient_data; rw [constant_embedding_factorization, ← map_add]; congr 1; rw [C_sub]; ring

theorem linear_factor_directional_order_1 {p : ℕ} [Fact p.Prime] (b : matrices_over_subring p) (s : ℝ) {k : ℤ} (hk : k ≠ 0)
    (α : matrices_over_subring p) : sum_109 (aeval_preserves_congruence b true s k (matrix_coefficient_data α)) =
      if aeval_preserves_congruence b true s k (algebraMap (matrices_over_subring p) (assemble_coefficient_data p) (b - α)) < mk s k then -k else 0 := by
  rw [linear_factor_change_of_center b α]
  split_ifs with h
  · rw [Valuation.map_add_eq_of_lt_left _ (by rwa [valuation_parameter]), valuation_parameter,
      sum_compl_coordinates_mk]
  · have eva_108 : aeval_preserves_congruence b true s k (algebraMap (matrices_over_subring p) (assemble_coefficient_data p) (b - α)) ≠ mk s k := by
      intro he
      have := order_constant b s k (b - α)
      rw [he, sum_compl_coordinates_mk] at this; exact hk (neg_eq_zero.mp this)
    have hlt : mk s k < aeval_preserves_congruence b true s k (algebraMap (matrices_over_subring p) (assemble_coefficient_data p) (b - α)) :=
      lt_of_le_of_ne (not_lt.mp h) (Ne.symm eva_108)
    rw [Valuation.map_add_eq_of_lt_right _ (by rwa [valuation_parameter]), order_constant]

theorem algebra_map_eq_leading_coeff_mul_roots {p : ℕ} [Fact p.Prime] (P : (matrices_over_subring p)[X]) :
    algebraMap (matrices_over_subring p)[X] (assemble_coefficient_data p) P =
      algebraMap (matrices_over_subring p) (assemble_coefficient_data p) P.leadingCoeff * (P.roots.map matrix_coefficient_data).prod := by
  have h := C_leadingCoeff_mul_prod_multiset_X_sub_C
    (IsAlgClosed.card_roots_eq_natDegree (k := matrices_over_subring p) (p := P))
  conv_lhs => rw [← h]
  rw [map_mul, map_multiset_prod, Multiset.map_map, constant_embedding_factorization]; rfl

theorem coefficient_order_mul {p : ℕ} [Fact p.Prime] (V : Valuation (assemble_coefficient_data p) Γ) {x y : assemble_coefficient_data p}
    (hx : x ≠ 0) (hy : y ≠ 0) : sum_109 (V (x * y)) = sum_109 (V x) + sum_109 (V y) := by
  rw [map_mul]; exact order_mul_15 ((V.ne_zero_iff).mpr hx) ((V.ne_zero_iff).mpr hy)

theorem prod_linear_factors_ne_zero_1 {p : ℕ} [Fact p.Prime] (M : Multiset (matrices_over_subring p)) :
    (M.map matrix_coefficient_data).prod ≠ 0 :=
  Multiset.prod_ne_zero (by simp [coefficient_data_ne_zero])

theorem order_product_linear_factors {p : ℕ} [Fact p.Prime] (V : Valuation (assemble_coefficient_data p) Γ) (M : Multiset (matrices_over_subring p)) :
    sum_109 (V (M.map matrix_coefficient_data).prod) = (M.map fun α => sum_109 (V (matrix_coefficient_data α))).sum := by
  induction M using Multiset.induction_on with
  | empty => simp [sum_compl_coordinates_one_eq_zero]
  | cons a M ih =>
    rw [Multiset.map_cons, Multiset.prod_cons,
      coefficient_order_mul V (coefficient_data_ne_zero a) (prod_linear_factors_ne_zero_1 M), ih]
    simp

theorem order_eq_sum_over_roots {p : ℕ} [Fact p.Prime] (V : Valuation (assemble_coefficient_data p) Γ)
    (hV : ∀ x : matrices_over_subring p, sum_109 (V (algebraMap (matrices_over_subring p) (assemble_coefficient_data p) x)) = 0) (g : assemble_coefficient_data p) (hg : g ≠ 0) :
    sum_109 (V g) = (g.num.roots.map fun α => sum_109 (V (matrix_coefficient_data α))).sum -
      (g.denom.roots.map fun α => sum_109 (V (matrix_coefficient_data α))).sum := by
  have hn : g.num ≠ 0 := fun h => hg (by rw [← RatFunc.num_div_denom g, h, map_zero, zero_div])
  have hd : g.denom ≠ 0 := RatFunc.denom_ne_zero g
  have hn' : algebraMap (matrices_over_subring p) (assemble_coefficient_data p) g.num.leadingCoeff ≠ 0 := by
    simpa using leadingCoeff_ne_zero.mpr hn
  have hd' : algebraMap (matrices_over_subring p) (assemble_coefficient_data p) g.denom.leadingCoeff ≠ 0 := by
    simpa using leadingCoeff_ne_zero.mpr hd
  have hD : algebraMap (matrices_over_subring p) (assemble_coefficient_data p) g.denom.leadingCoeff * (g.denom.roots.map matrix_coefficient_data).prod
      ≠ 0 := mul_ne_zero hd' (prod_linear_factors_ne_zero_1 _)
  conv_lhs => rw [← RatFunc.num_div_denom g, algebra_map_eq_leading_coeff_mul_roots g.num, algebra_map_eq_leading_coeff_mul_roots g.denom]
  rw [div_eq_mul_inv, coefficient_order_mul V (mul_ne_zero hn' (prod_linear_factors_ne_zero_1 _))
      (inv_ne_zero hD), map_inv₀, order_inv,
    coefficient_order_mul V hn' (prod_linear_factors_ne_zero_1 _),
    coefficient_order_mul V hd' (prod_linear_factors_ne_zero_1 _),
    hV, hV, order_product_linear_factors, order_product_linear_factors]
  ring

theorem constant_lt_iff_mem_open_ball {p : ℕ} [Fact p.Prime] (b : matrices_over_subring p) (s : ℝ) (α : matrices_over_subring p) :
    aeval_preserves_congruence b true s (-1) (algebraMap (matrices_over_subring p) (assemble_coefficient_data p) (b - α)) < mk s (-1) ↔ ‖α - b‖ < Real.exp s := by
  rw [norm_sub_rev]
  by_cases h : b - α = 0
  · rw [h, map_zero, map_zero, norm_zero]
    exact ⟨fun _ => Real.exp_pos s, fun _ => zero_lt_iff.mpr (lex_mk_ne_zero _ _)⟩
  rw [valuation_algebra_map_scalar b s _ h, mk_lt_mk_iff_2, ← Real.log_lt_iff_lt_exp (norm_pos_iff.mpr h)]
  constructor
  · rintro (h1 | ⟨_, h2⟩)
    · exact h1
    · omega
  · intro h1; exact Or.inl h1

theorem constant_lt_iff_mem_closed_ball {p : ℕ} [Fact p.Prime] (b : matrices_over_subring p) (s : ℝ) (α : matrices_over_subring p) :
    aeval_preserves_congruence b true s 1 (algebraMap (matrices_over_subring p) (assemble_coefficient_data p) (b - α)) < mk s 1 ↔ ‖α - b‖ ≤ Real.exp s := by
  rw [norm_sub_rev]
  by_cases h : b - α = 0
  · rw [h, map_zero, map_zero, norm_zero]
    exact ⟨fun _ => (Real.exp_pos s).le, fun _ => zero_lt_iff.mpr (lex_mk_ne_zero _ _)⟩
  rw [valuation_algebra_map_scalar b s _ h, mk_lt_mk_iff_2, ← Real.log_le_iff_le_exp (norm_pos_iff.mpr h)]
  constructor
  · rintro (h1 | ⟨h1, _⟩)
    · exact h1.le
    · exact h1.le
  · intro h1
    rcases h1.lt_or_eq with h1 | h1
    · exact Or.inl h1
    · exact Or.inr ⟨h1, by norm_num⟩

theorem norm_sub_le_max {p : ℕ} [Fact p.Prime] (x y z : matrices_over_subring p) :
    ‖x - z‖ ≤ max ‖x - y‖ ‖y - z‖ := by
  have := IsUltrametricDist.norm_add_le_max (x - y) (y - z)
  rwa [sub_add_sub_cancel] at this

theorem representative_distance_bound {p : ℕ} [Fact p.Prime] (s : ℝ) (x : matrices_over_subring p) :
    ‖binary_form_eq_sum_monomials s x - x‖ < Real.exp s :=
  Classical.epsilon_spec (p := fun y => ‖y - x‖ < Real.exp s) ⟨x, by simp [Real.exp_pos]⟩

theorem ball_class_eq_of_close {p : ℕ} [Fact p.Prime] (s : ℝ) {x y : matrices_over_subring p}
    (h : ‖x - y‖ < Real.exp s) : binary_form_eq_sum_monomials s x = binary_form_eq_sum_monomials s y := by
  unfold binary_form_eq_sum_monomials; congr 1; funext z; apply propext; constructor
  · intro hz; exact lt_of_le_of_lt (norm_sub_le_max z x y) (max_lt hz h)
  · intro hz; exact lt_of_le_of_lt (norm_sub_le_max z y x) (max_lt hz (by rwa [norm_sub_rev]))

theorem ball_representative_idempotent {p : ℕ} [Fact p.Prime] (s : ℝ) (α : matrices_over_subring p) : binary_form_eq_sum_monomials s (binary_form_eq_sum_monomials s α) = binary_form_eq_sum_monomials s α :=
  ball_class_eq_of_close s (representative_distance_bound s α)

theorem norm_sub_lt_iff_ball_class_eq {p : ℕ} [Fact p.Prime] (s : ℝ) {x : matrices_over_subring p} (hx : binary_form_eq_sum_monomials s x = x)
    (α : matrices_over_subring p) : ‖α - x‖ < Real.exp s ↔ binary_form_eq_sum_monomials s α = x := by
  constructor
  · intro h; rw [ball_class_eq_of_close s h, hx]
  · intro h; rw [← h, norm_sub_rev]; exact representative_distance_bound s α

theorem representative_mem_ball {p : ℕ} [Fact p.Prime] (Z : Finset (matrices_over_subring p)) (s : ℝ) (x : matrices_over_subring p) :
    ‖finite_matrix_transform Z s x - x‖ < Real.exp s := by
  unfold finite_matrix_transform; split_ifs with h
  · obtain ⟨y, hy, h2⟩ := h
    exact (Classical.epsilon_spec (p := fun y => y ∈ Z ∧ ‖y - x‖ < Real.exp s) ⟨y, hy, h2⟩).2
  · simp [Real.exp_pos]

theorem linear_factor_order_on_closed_ball {p : ℕ} [Fact p.Prime] (a : matrices_over_subring p) (s : ℝ) (α : matrices_over_subring p) :
    sum_109 (aeval_preserves_congruence a true s 1 (matrix_coefficient_data α)) = if ‖α - a‖ ≤ Real.exp s then -1 else 0 := by
  rw [linear_factor_directional_order_1 a s one_ne_zero α]; simp only [constant_lt_iff_mem_closed_ball]

theorem linear_factor_residue_order {p : ℕ} [Fact p.Prime] (Z : Finset (matrices_over_subring p)) (s : ℝ) {x : matrices_over_subring p}
    (hx : binary_form_eq_sum_monomials s x = x) (α : matrices_over_subring p) :
    sum_109 (aeval_preserves_congruence (finite_matrix_transform Z s x) true s (-1) (matrix_coefficient_data α)) = if binary_form_eq_sum_monomials s α = x then 1 else 0 := by
  rw [linear_factor_directional_order_1 _ s (by norm_num) α]; simp only [constant_lt_iff_mem_open_ball]
  have : ‖α - finite_matrix_transform Z s x‖ < Real.exp s ↔ binary_form_eq_sum_monomials s α = x := by
    rw [← norm_sub_lt_iff_ball_class_eq s hx α]; constructor
    · intro h
      exact lt_of_le_of_lt (norm_sub_le_max α (finite_matrix_transform Z s x) x) (max_lt h (representative_mem_ball Z s x))
    · intro h
      exact lt_of_le_of_lt (norm_sub_le_max α x (finite_matrix_transform Z s x))
        (max_lt h (by rw [norm_sub_rev]; exact representative_mem_ball Z s x))
  simp only [this, neg_neg]

def prime_class {p : ℕ} [Fact p.Prime] (a : matrices_over_subring p) (s : ℝ) (α : matrices_over_subring p) : padic_neighborhood a s :=
  if h : ‖binary_form_eq_sum_monomials s α - a‖ ≤ Real.exp s ∧ binary_form_eq_sum_monomials s (binary_form_eq_sum_monomials s α) = binary_form_eq_sum_monomials s α then some ⟨binary_form_eq_sum_monomials s α, h⟩
  else none

theorem directional_order_formula {p : ℕ} [Fact p.Prime] (Z : Finset (matrices_over_subring p)) (a : matrices_over_subring p) (s : ℝ)
    (S : Finset (padic_neighborhood a s)) (α : matrices_over_subring p) (h0 : none ∈ S) (h1 : prime_class a s α ∈ S) :
    ∑ d ∈ S, sum_109 (aeval_preserves_congruence (extend_on_option Z a s d) true s (directional_order d) (matrix_coefficient_data α)) = 0 := by
  by_cases hα : ‖α - a‖ ≤ Real.exp s
  · have wed_100 : ‖binary_form_eq_sum_monomials s α - a‖ ≤ Real.exp s ∧ binary_form_eq_sum_monomials s (binary_form_eq_sum_monomials s α) = binary_form_eq_sum_monomials s α :=
      ⟨le_trans (norm_sub_le_max _ α a) (max_le (representative_distance_bound s α).le hα),
        ball_representative_idempotent s α⟩
    have hd : prime_class a s α = some ⟨binary_form_eq_sum_monomials s α, wed_100⟩ := by
      unfold prime_class; rw [dif_pos wed_100]
    rw [hd] at h1
    have exists_ad_nilpotent_eigenvector_of_row_pairings : ∀ d ∈ S, sum_109 (aeval_preserves_congruence (extend_on_option Z a s d) true s (directional_order d) (matrix_coefficient_data α)) =
        (if d = none then -1 else 0) + (if d = some ⟨binary_form_eq_sum_monomials s α, wed_100⟩ then 1 else 0) := by
      intro d _
      rcases d with _ | x
      · show sum_109 (aeval_preserves_congruence a true s 1 (matrix_coefficient_data α)) = _
        rw [linear_factor_order_on_closed_ball, if_pos hα]; simp
      · show sum_109 (aeval_preserves_congruence (finite_matrix_transform Z s x.1) true s (-1) (matrix_coefficient_data α)) = _
        rw [linear_factor_residue_order Z s x.2.2 α, if_neg (Option.some_ne_none x), zero_add]
        by_cases hx : binary_form_eq_sum_monomials s α = x.1
        · obtain rfl : x = ⟨binary_form_eq_sum_monomials s α, wed_100⟩ := Subtype.ext hx.symm
          simp
        · rw [if_neg hx, if_neg (fun h => hx (congrArg Subtype.val (Option.some.inj h)).symm)]
    rw [Finset.sum_congr rfl exists_ad_nilpotent_eigenvector_of_row_pairings, Finset.sum_add_distrib, Finset.sum_ite_eq' S none,
      Finset.sum_ite_eq' S, if_pos h0, if_pos h1]
    norm_num
  · apply Finset.sum_eq_zero; intro d _
    rcases d with _ | x
    · show sum_109 (aeval_preserves_congruence a true s 1 (matrix_coefficient_data α)) = 0
      rw [linear_factor_order_on_closed_ball, if_neg hα]
    · show sum_109 (aeval_preserves_congruence (finite_matrix_transform Z s x.1) true s (-1) (matrix_coefficient_data α)) = 0
      rw [linear_factor_residue_order Z s x.2.2 α, if_neg]; intro h; apply hα
      exact le_trans (norm_sub_le_max α x.1 a)
        (max_le ((norm_sub_lt_iff_ball_class_eq s x.2.2 α).mpr h).le x.2.1)

theorem direction_order_sum {p : ℕ} [Fact p.Prime] (Z : Finset (matrices_over_subring p)) (a : matrices_over_subring p) (s : ℝ)
    (x : {x : matrices_over_subring p // ‖x - a‖ ≤ Real.exp s ∧ binary_form_eq_sum_monomials s x = x}) (α : matrices_over_subring p)
    (h : prime_class a s α ≠ some x) :
    sum_109 (aeval_preserves_congruence (finite_matrix_transform Z s x.1) true s (-1) (matrix_coefficient_data α)) = 0 := by
  rw [linear_factor_residue_order Z s x.2.2 α, if_neg]; intro he; apply h
  unfold prime_class
  rw [dif_pos (by rw [he]; exact x.2)]; congr 1; exact Subtype.ext he

theorem sum_multiset_map_comm {ι β : Type*} (S : Finset ι) (M : Multiset β) (f : ι → β → ℤ) :
    ∑ d ∈ S, (M.map (f d)).sum = (M.map fun α => ∑ d ∈ S, f d α).sum := by
  induction M using Multiset.induction_on with
  | empty => simp
  | cons a M ih => simp [Finset.sum_add_distrib, ih]

def prime_support_3 {p : ℕ} [Fact p.Prime] (a : matrices_over_subring p) (s : ℝ) (g : assemble_coefficient_data p) : Finset (padic_neighborhood a s) :=
  insert none ((g.num.roots + g.denom.roots).toFinset.image (prime_class a s))

theorem directional_order_vanishes {p : ℕ} [Fact p.Prime] (Z : Finset (matrices_over_subring p)) (a : matrices_over_subring p) (s : ℝ)
    (g : assemble_coefficient_data p) (d : padic_neighborhood a s) (hd : d ∉ prime_support_3 a s g) :
    sum_109 (aeval_preserves_congruence (extend_on_option Z a s d) true s (directional_order d) g) = 0 := by
  by_cases hg : g = 0
  · rw [hg, map_zero, zero_order_eq_zero]
  rcases d with _ | x
  · exact absurd (Finset.mem_insert_self _ _) hd
  rw [order_eq_sum_over_roots _ (order_constant _ _ _) g hg]
  have hz : ∀ α ∈ g.num.roots + g.denom.roots,
      sum_109 (aeval_preserves_congruence (extend_on_option Z a s (some x)) true s (directional_order (some x)) (matrix_coefficient_data α)) = 0 := by
    intro α hα; apply direction_order_sum; intro he; apply hd
    exact Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨α, Multiset.mem_toFinset.mpr hα, he⟩)
  rw [Multiset.sum_eq_zero, Multiset.sum_eq_zero, sub_zero]
  · intro y hy; obtain ⟨α, hα, rfl⟩ := Multiset.mem_map.mp hy
    exact hz α (Multiset.mem_add.mpr (Or.inr hα))
  · intro y hy; obtain ⟨α, hα, rfl⟩ := Multiset.mem_map.mp hy
    exact hz α (Multiset.mem_add.mpr (Or.inl hα))

theorem finite_direction_order_support {p : ℕ} [Fact p.Prime] (Z : Finset (matrices_over_subring p)) (a : matrices_over_subring p) (s : ℝ) (g : assemble_coefficient_data p) :
    {d : padic_neighborhood a s | sum_109 (aeval_preserves_congruence (extend_on_option Z a s d) true s (directional_order d) g) ≠ 0}.Finite :=
  (prime_support_3 a s g).finite_toSet.subset fun d hd => by
    by_contra h; exact hd (directional_order_vanishes Z a s g d h)

theorem sum_directional_orders_eq_zero {p : ℕ} [Fact p.Prime] (Z : Finset (matrices_over_subring p)) (a : matrices_over_subring p) (s : ℝ) (g : assemble_coefficient_data p) :
    ∑ᶠ d : padic_neighborhood a s, sum_109 (aeval_preserves_congruence (extend_on_option Z a s d) true s (directional_order d) g) = 0 := by
  rw [finsum_eq_sum_of_support_subset _ (s := prime_support_3 a s g) fun d hd => by
    by_contra h; exact (Function.mem_support.mp hd) (directional_order_vanishes Z a s g d h)]
  by_cases hg : g = 0
  · apply Finset.sum_eq_zero; intro d _; rw [hg, map_zero, zero_order_eq_zero]
  rw [Finset.sum_congr rfl fun d _ => order_eq_sum_over_roots _ (order_constant _ _ _) g hg,
    Finset.sum_sub_distrib, sum_multiset_map_comm, sum_multiset_map_comm, Multiset.sum_eq_zero,
    Multiset.sum_eq_zero, sub_zero]
  · intro y hy; obtain ⟨α, hα, rfl⟩ := Multiset.mem_map.mp hy
    exact directional_order_formula Z a s _ α (Finset.mem_insert_self _ _) (Finset.mem_insert_of_mem
      (Finset.mem_image.mpr ⟨α, Multiset.mem_toFinset.mpr (Multiset.mem_add.mpr (Or.inr hα)), rfl⟩))
  · intro y hy; obtain ⟨α, hα, rfl⟩ := Multiset.mem_map.mp hy
    exact directional_order_formula Z a s _ α (Finset.mem_insert_self _ _) (Finset.mem_insert_of_mem
      (Finset.mem_image.mpr ⟨α, Multiset.mem_toFinset.mpr (Multiset.mem_add.mpr (Or.inl hα)), rfl⟩))

theorem valuation_div_lt_one_of_lt {p : ℕ} [Fact p.Prime] (V : Valuation (assemble_coefficient_data p) Γ) {x y : assemble_coefficient_data p}
    (hy : y ≠ 0) (h : V x < V y) : V (x / y) < 1 := by
  rw [Valuation.map_div]; exact (div_lt_one₀ (zero_lt_iff.mpr ((V.ne_zero_iff).mpr hy))).mpr h

theorem valuation_eq_one_of_sub_one_lt_one_2 {p : ℕ} [Fact p.Prime] (V : Valuation (assemble_coefficient_data p) Γ) {x : assemble_coefficient_data p}
    (h : V (x - 1) < 1) : V x = 1 := by
  have := Valuation.map_one_add_of_lt V h; rwa [add_sub_cancel] at this

theorem valuation_mul_sub_one_lt_one {p : ℕ} [Fact p.Prime] (V : Valuation (assemble_coefficient_data p) Γ) {x y : assemble_coefficient_data p}
    (hx : V (x - 1) < 1) (hy : V (y - 1) < 1) : V (x * y - 1) < 1 := by
  have : x * y - 1 = x * (y - 1) + (x - 1) := by ring
  rw [this]; apply Valuation.map_add_lt V
  · rw [map_mul, valuation_eq_one_of_sub_one_lt_one_2 V hx, one_mul]; exact hy
  · exact hx

theorem valuation_div_sub_one_lt_one_1 {p : ℕ} [Fact p.Prime] (V : Valuation (assemble_coefficient_data p) Γ) {x y : assemble_coefficient_data p}
    (hx : V (x - 1) < 1) (hy : V (y - 1) < 1) : V (x / y - 1) < 1 := by
  have hy0 : y ≠ 0 := by
    rintro rfl; rw [zero_sub, Valuation.map_neg, map_one] at hy; exact lt_irrefl _ hy
  have : x / y - 1 = ((x - 1) - (y - 1)) / y := by field_simp; ring
  rw [this, Valuation.map_div, valuation_eq_one_of_sub_one_lt_one_2 V hy, div_one]
  exact lt_of_le_of_lt (Valuation.map_sub V _ _) (max_lt hx hy)

theorem valuation_prod_sub_one_lt_one_1 {p : ℕ} [Fact p.Prime] (V : Valuation (assemble_coefficient_data p) Γ) (u : matrices_over_subring p → assemble_coefficient_data p)
    (hu : ∀ α, V (u α - 1) < 1) (M : Multiset (matrices_over_subring p)) : V ((M.map u).prod - 1) < 1 := by
  induction M using Multiset.induction_on with
  | empty => simp
  | cons a M ih => rw [Multiset.map_cons, Multiset.prod_cons]; exact valuation_mul_sub_one_lt_one V (hu a) ih

theorem order_pow_1 {γ : Γ} (h : γ ≠ 0) (n : ℕ) : sum_109 (γ ^ n) = n * sum_109 γ := by
  induction n with
  | zero => simp [sum_compl_coordinates_one_eq_zero]
  | succ n ih => rw [pow_succ, order_mul_15 (pow_ne_zero _ h) h, ih]; push_cast; ring

theorem prod_scaled_powers {p : ℕ} [Fact p.Prime] (y : assemble_coefficient_data p) (c : matrices_over_subring p → matrices_over_subring p) (e : matrices_over_subring p → ℕ)
    (u : matrices_over_subring p → assemble_coefficient_data p) (h : ∀ α, matrix_coefficient_data α = algebraMap (matrices_over_subring p) (assemble_coefficient_data p) (c α) * y ^ e α * u α)
    (M : Multiset (matrices_over_subring p)) : (M.map matrix_coefficient_data).prod =
      algebraMap (matrices_over_subring p) (assemble_coefficient_data p) (M.map c).prod * y ^ (M.map e).sum * (M.map u).prod := by
  induction M using Multiset.induction_on with
  | empty => simp
  | cons a M ih =>
    simp only [Multiset.map_cons, Multiset.prod_cons, Multiset.sum_cons, ih, map_mul, pow_add]
    rw [h a]; ring

theorem valuation_lt_of_root_distance {p : ℕ} [Fact p.Prime] (b : matrices_over_subring p) (s : ℝ) {k : ℤ} (hk : k ≠ 0) (α : matrices_over_subring p)
    (h : ¬ aeval_preserves_congruence b true s k (algebraMap (matrices_over_subring p) (assemble_coefficient_data p) (b - α)) < mk s k) :
    mk s k < aeval_preserves_congruence b true s k (algebraMap (matrices_over_subring p) (assemble_coefficient_data p) (b - α)) ∧ b - α ≠ 0 := by
  have eva_108 : aeval_preserves_congruence b true s k (algebraMap (matrices_over_subring p) (assemble_coefficient_data p) (b - α)) ≠ mk s k := by
    intro he; have := order_constant b s k (b - α); rw [he, sum_compl_coordinates_mk] at this
    exact hk (neg_eq_zero.mp this)
  refine ⟨lt_of_le_of_ne (not_lt.mp h) (Ne.symm eva_108), fun h0 => h ?_⟩
  rw [h0, map_zero, map_zero]; exact zero_lt_iff.mpr (lex_mk_ne_zero _ _)

theorem linear_factor_map_identity {p : ℕ} [Fact p.Prime] (b : matrices_over_subring p) (s : ℝ) {k : ℤ} (hk : k ≠ 0) :
    ∃ (c : matrices_over_subring p → matrices_over_subring p) (e : matrices_over_subring p → ℕ) (u : matrices_over_subring p → assemble_coefficient_data p), (∀ α, c α ≠ 0) ∧
      (∀ α, matrix_coefficient_data α = algebraMap (matrices_over_subring p) (assemble_coefficient_data p) (c α) * matrix_coefficient_data b ^ e α * u α) ∧
      ∀ α, aeval_preserves_congruence b true s k (u α - 1) < 1 := by
  have h_ne_zero_1086 : matrix_coefficient_data b ≠ 0 := coefficient_data_ne_zero b
  refine ⟨fun α => if aeval_preserves_congruence b true s k (algebraMap (matrices_over_subring p) (assemble_coefficient_data p) (b - α)) < mk s k then 1 else b - α,
    fun α => if aeval_preserves_congruence b true s k (algebraMap (matrices_over_subring p) (assemble_coefficient_data p) (b - α)) < mk s k then 1 else 0,
    fun α => if aeval_preserves_congruence b true s k (algebraMap (matrices_over_subring p) (assemble_coefficient_data p) (b - α)) < mk s k then
      matrix_coefficient_data α / matrix_coefficient_data b else matrix_coefficient_data α / algebraMap (matrices_over_subring p) (assemble_coefficient_data p) (b - α),
    ?_, ?_, ?_⟩
  · intro α; by_cases h : aeval_preserves_congruence b true s k (algebraMap (matrices_over_subring p) (assemble_coefficient_data p) (b - α)) < mk s k
    · simp only [h, if_true]; exact one_ne_zero
    · simp only [h, if_false]; exact (valuation_lt_of_root_distance b s hk α h).2
  · intro α; by_cases h : aeval_preserves_congruence b true s k (algebraMap (matrices_over_subring p) (assemble_coefficient_data p) (b - α)) < mk s k
    · simp only [h, if_true]; rw [map_one, one_mul, pow_one, mul_div_cancel₀ _ h_ne_zero_1086]
    · simp only [h, if_false]
      have hC : algebraMap (matrices_over_subring p) (assemble_coefficient_data p) (b - α) ≠ 0 :=
        (_root_.map_ne_zero _).mpr (valuation_lt_of_root_distance b s hk α h).2
      rw [pow_zero, mul_one, mul_div_cancel₀ _ hC]
  · intro α; by_cases h : aeval_preserves_congruence b true s k (algebraMap (matrices_over_subring p) (assemble_coefficient_data p) (b - α)) < mk s k
    · simp only [h, if_true]
      have : matrix_coefficient_data α / matrix_coefficient_data b - 1 =
          algebraMap (matrices_over_subring p) (assemble_coefficient_data p) (b - α) / matrix_coefficient_data b := by
        rw [linear_factor_change_of_center b α, add_div, div_self h_ne_zero_1086]; ring
      rw [this]; exact valuation_div_lt_one_of_lt _ h_ne_zero_1086 (by rwa [valuation_parameter])
    · simp only [h, if_false]
      have hC : algebraMap (matrices_over_subring p) (assemble_coefficient_data p) (b - α) ≠ 0 :=
        (_root_.map_ne_zero _).mpr (valuation_lt_of_root_distance b s hk α h).2
      have : matrix_coefficient_data α / algebraMap (matrices_over_subring p) (assemble_coefficient_data p) (b - α) - 1 =
          matrix_coefficient_data b / algebraMap (matrices_over_subring p) (assemble_coefficient_data p) (b - α) := by
        rw [linear_factor_change_of_center b α, add_div, div_self hC]; ring
      rw [this]
      exact valuation_div_lt_one_of_lt _ hC (by rw [valuation_parameter]; exact (valuation_lt_of_root_distance b s hk α h).1)

theorem translated_difference_valuation_lt_one {p : ℕ} [Fact p.Prime] (b : matrices_over_subring p) (s : ℝ) {k : ℤ} (hk : k ≠ 0)
    (g : assemble_coefficient_data p) (hg1 : aeval_preserves_congruence b true s k g ≤ 1) :
    ∃ x : matrices_over_subring p, aeval_preserves_congruence b true s k (g - algebraMap (matrices_over_subring p) (assemble_coefficient_data p) x) < 1 := by
  by_cases hlt : aeval_preserves_congruence b true s k g < 1
  · exact ⟨0, by rwa [map_zero, sub_zero]⟩
  have hV1 : aeval_preserves_congruence b true s k g = 1 := le_antisymm hg1 (not_lt.mp hlt)
  have hg : g ≠ 0 := by rintro rfl; rw [map_zero] at hV1; exact zero_ne_one hV1
  obtain ⟨c, e, u, hc, h_mem_1416, hu⟩ := linear_factor_map_identity b s hk
  have hn : g.num ≠ 0 := fun h => hg (by rw [← RatFunc.num_div_denom g, h, map_zero, zero_div])
  have hd : g.denom ≠ 0 := RatFunc.denom_ne_zero g
  have h_ne_zero_1086 : matrix_coefficient_data b ≠ 0 := coefficient_data_ne_zero b
  set V := aeval_preserves_congruence b true s k with hV
  set ArithmeticCompatibility := matrix_coefficient_data b with h_arg_4679
  set PeriodIsogenyData := (g.num.roots.map u).prod with h_ne_zero_462
  set h_loc_19885 := (g.denom.roots.map u).prod with pairwise_disjoint_1
  set nN := (g.num.roots.map e).sum with hnN
  set degree_expression_le_exp := (g.denom.roots.map e).sum with h_le_3980
  set ModularBranchData := (g.num.roots.map c).prod with h_mem_1963
  set BoundedMatrixComparison := (g.denom.roots.map c).prod with h_loc_13041
  have h_lt_743 : V (PeriodIsogenyData - 1) < 1 := valuation_prod_sub_one_lt_one_1 V u hu g.num.roots
  have h_lt_889 : V (h_loc_19885 - 1) < 1 := valuation_prod_sub_one_lt_one_1 V u hu g.denom.roots
  have h_ne_zero_848 : h_loc_19885 ≠ 0 := fun h => by
    rw [h, zero_sub, Valuation.map_neg, map_one] at h_lt_889; exact lt_irrefl _ h_lt_889
  have hW : V (PeriodIsogenyData / h_loc_19885 - 1) < 1 := valuation_div_sub_one_lt_one_1 V h_lt_743 h_lt_889
  have h_ne_zero_699 : PeriodIsogenyData / h_loc_19885 ≠ 0 := fun h => by
    rw [h, zero_sub, Valuation.map_neg, map_one] at hW; exact lt_irrefl _ hW
  have h_ne_zero_1186 : ModularBranchData ≠ 0 := Multiset.prod_ne_zero (by simp [hc])
  have h_ne_zero_1234 : BoundedMatrixComparison ≠ 0 := Multiset.prod_ne_zero (by simp [hc])
  have hln : g.num.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hn
  have h_diff_61 : g.denom.leadingCoeff ≠ 0 := leadingCoeff_ne_zero.mpr hd
  have hA : algebraMap (matrices_over_subring p)[X] (assemble_coefficient_data p) g.num = algebraMap (matrices_over_subring p) (assemble_coefficient_data p) g.num.leadingCoeff *
      (algebraMap (matrices_over_subring p) (assemble_coefficient_data p) ModularBranchData * ArithmeticCompatibility ^ nN * PeriodIsogenyData) := by
    rw [algebra_map_eq_leading_coeff_mul_roots, prod_scaled_powers ArithmeticCompatibility c e u h_mem_1416]
  have hB : algebraMap (matrices_over_subring p)[X] (assemble_coefficient_data p) g.denom = algebraMap (matrices_over_subring p) (assemble_coefficient_data p) g.denom.leadingCoeff *
      (algebraMap (matrices_over_subring p) (assemble_coefficient_data p) BoundedMatrixComparison * ArithmeticCompatibility ^ degree_expression_le_exp * h_loc_19885) := by
    rw [algebra_map_eq_leading_coeff_mul_roots, prod_scaled_powers ArithmeticCompatibility c e u h_mem_1416]
  set c0 := g.num.leadingCoeff * ModularBranchData / (g.denom.leadingCoeff * BoundedMatrixComparison) with hc0
  have h_le_5496 : c0 ≠ 0 := div_ne_zero (mul_ne_zero hln h_ne_zero_1186) (mul_ne_zero h_diff_61 h_ne_zero_1234)
  have analytic_geometry : algebraMap (matrices_over_subring p) (assemble_coefficient_data p) c0 ≠ 0 := (_root_.map_ne_zero _).mpr h_le_5496
  have hlo_102 : g * ArithmeticCompatibility ^ degree_expression_le_exp = algebraMap (matrices_over_subring p) (assemble_coefficient_data p) c0 * ArithmeticCompatibility ^ nN * (PeriodIsogenyData / h_loc_19885) := by
    have hg' := RatFunc.num_div_denom g
    rw [hA, hB] at hg'
    rw [← hg', hc0, map_div₀, map_mul, map_mul]
    have h1 : algebraMap (matrices_over_subring p) (assemble_coefficient_data p) g.denom.leadingCoeff ≠ 0 := (_root_.map_ne_zero _).mpr h_diff_61
    have h2 : algebraMap (matrices_over_subring p) (assemble_coefficient_data p) BoundedMatrixComparison ≠ 0 := (_root_.map_ne_zero _).mpr h_ne_zero_1234
    field_simp
  have finite_criterion_of_specialization : sum_109 (V (g * ArithmeticCompatibility ^ degree_expression_le_exp)) =
      sum_109 (V (algebraMap (matrices_over_subring p) (assemble_coefficient_data p) c0 * ArithmeticCompatibility ^ nN * (PeriodIsogenyData / h_loc_19885))) := by rw [hlo_102]
  rw [coefficient_order_mul V hg (pow_ne_zero _ h_ne_zero_1086),
    coefficient_order_mul V (mul_ne_zero analytic_geometry (pow_ne_zero _ h_ne_zero_1086)) h_ne_zero_699,
    coefficient_order_mul V analytic_geometry (pow_ne_zero _ h_ne_zero_1086), map_pow, map_pow,
    order_pow_1 ((V.ne_zero_iff).mpr h_ne_zero_1086), order_pow_1 ((V.ne_zero_iff).mpr h_ne_zero_1086),
    order_constant, hV1, valuation_eq_one_of_sub_one_lt_one_2 V hW, sum_compl_coordinates_one_eq_zero, h_arg_4679, valuation_parameter,
    sum_compl_coordinates_mk] at finite_criterion_of_specialization
  have hnn : degree_expression_le_exp = nN := by
    have : (degree_expression_le_exp : ℤ) * -k = (nN : ℤ) * -k := by linarith
    exact_mod_cast mul_right_cancel₀ (neg_ne_zero.mpr hk) this
  rw [hnn] at hlo_102
  have hg2 : g = algebraMap (matrices_over_subring p) (assemble_coefficient_data p) c0 * (PeriodIsogenyData / h_loc_19885) := by
    apply mul_right_cancel₀ (pow_ne_zero nN h_ne_zero_1086)
    rw [hlo_102]; ring
  refine ⟨c0, ?_⟩
  have hVc : V (algebraMap (matrices_over_subring p) (assemble_coefficient_data p) c0) = 1 := by
    have := hV1; rw [hg2, map_mul, valuation_eq_one_of_sub_one_lt_one_2 V hW, mul_one] at this; exact this
  rw [hg2, ← mul_sub_one, map_mul, hVc, one_mul]; exact hW

theorem gauss_constant_independent_of_order {p : ℕ} [Fact p.Prime] (b b' : matrices_over_subring p) (s : ℝ) (k k' : ℤ) (x : matrices_over_subring p) :
    aeval_preserves_congruence b true s k (algebraMap (matrices_over_subring p) (assemble_coefficient_data p) x) = aeval_preserves_congruence b' true s k' (algebraMap (matrices_over_subring p) (assemble_coefficient_data p) x) := by
  by_cases hx : x = 0
  · simp [hx]
  rw [valuation_algebra_map_scalar b s k hx, valuation_algebra_map_scalar b' s k' hx]

theorem exists_point_of_directional_bound (p : ℕ) [Fact p.Prime] (Z : Finset (matrices_over_subring p)) (a c : matrices_over_subring p) :
    (∀ (d : padic_neighborhood a (Real.log ‖c‖)) (g : assemble_coefficient_data p),
      aeval_preserves_congruence (extend_on_option Z a (Real.log ‖c‖) d) true (Real.log ‖c‖) (directional_order d) g ≤ 1 →
      ∃ x : matrices_over_subring p, aeval_preserves_congruence (extend_on_option Z a (Real.log ‖c‖) d) true (Real.log ‖c‖) (directional_order d)
        (g - algebraMap (matrices_over_subring p) (assemble_coefficient_data p) x) < 1) ∧
    (∀ g : assemble_coefficient_data p, {d : padic_neighborhood a (Real.log ‖c‖) |
      sum_109 (aeval_preserves_congruence (extend_on_option Z a (Real.log ‖c‖) d) true (Real.log ‖c‖) (directional_order d) g) ≠ 0}.Finite) ∧
    (∀ g : assemble_coefficient_data p, ∑ᶠ d : padic_neighborhood a (Real.log ‖c‖),
      sum_109 (aeval_preserves_congruence (extend_on_option Z a (Real.log ‖c‖) d) true (Real.log ‖c‖) (directional_order d) g) = 0) ∧
    (∀ g : assemble_coefficient_data p, (∀ d : padic_neighborhood a (Real.log ‖c‖),
      aeval_preserves_congruence (extend_on_option Z a (Real.log ‖c‖) d) true (Real.log ‖c‖) (directional_order d) g ≤ 1) →
      ∃ x : matrices_over_subring p, aeval_preserves_congruence a true (Real.log ‖c‖) 0 (g - algebraMap (matrices_over_subring p) (assemble_coefficient_data p) x) < 1) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro d g hg
    rcases d with _ | x
    · exact translated_difference_valuation_lt_one (k := 1) a _ one_ne_zero g hg
    · exact translated_difference_valuation_lt_one (k := -1) (finite_matrix_transform Z _ x.1) _ (by norm_num) g hg
  · intro g; exact finite_direction_order_support Z a _ g
  · intro g; exact sum_directional_orders_eq_zero Z a _ g
  · intro g hreg
    set s := Real.log ‖c‖ with hs
    have hE := exists_congruent_matrix_approximation p (fun y => y) Z a c
    obtain ⟨x, hx⟩ := translated_difference_valuation_lt_one (k := 1) a s one_ne_zero g (hreg none)
    refine ⟨x, ?_⟩
    set h := g - algebraMap (matrices_over_subring p) (assemble_coefficient_data p) x with hh
    by_cases h0 : h = 0
    · rw [h0, map_zero]; exact zero_lt_one
    have log_height_le_of_size_bound : ∀ d : padic_neighborhood a s,
        eta_100 (aeval_preserves_congruence (extend_on_option Z a s d) true s (directional_order d) h) = eta_100 (aeval_preserves_congruence a true s 0 h) :=
      fun d => hE.2.2.2.1 _ _ h (hE.1 d)
    have eva_108 : ∀ (b : matrices_over_subring p) (k : ℤ), aeval_preserves_congruence b true s k h ≠ 0 :=
      fun b k => (Valuation.ne_zero_iff _).mpr h0
    by_cases hL : eta_100 (aeval_preserves_congruence a true s 0 h) < 0
    · rw [reconstruct_from_coordinates (eva_108 a 0), ← mk_zero_zero_3, mk_lt_mk_iff_2]; exact Or.inl hL
    exfalso
    have h_loc_16991 : eta_100 (aeval_preserves_congruence a true s 1 h) = eta_100 (aeval_preserves_congruence a true s 0 h) := log_height_le_of_size_bound none
    have height_linear_forms_le := hx
    rw [reconstruct_from_coordinates (eva_108 a 1), ← mk_zero_zero_3, mk_lt_mk_iff_2, h_loc_16991] at height_linear_forms_le
    rcases height_linear_forms_le with height_linear_forms_le | ⟨h_lt_325, finite_criterion_of_specialization⟩
    · exact hL height_linear_forms_le
    have hxv : aeval_preserves_congruence a true s 1 (algebraMap (matrices_over_subring p) (assemble_coefficient_data p) x) ≤ 1 := by
      have : algebraMap (matrices_over_subring p) (assemble_coefficient_data p) x = g - h := by rw [hh]; ring
      rw [this]; exact le_trans (Valuation.map_sub _ _ _) (max_le (hreg none) hx.le)
    have hdn : ∀ y, 0 ≤ sum_109 (aeval_preserves_congruence (extend_on_option Z a s (some y)) true s (directional_order (some y)) h) := by
      intro y
      have h1 : aeval_preserves_congruence (extend_on_option Z a s (some y)) true s (directional_order (some y)) h ≤ 1 := by
        rw [hh]; refine le_trans (Valuation.map_sub _ _ _) (max_le (hreg (some y)) ?_)
        rw [gauss_constant_independent_of_order _ a s _ 1]; exact hxv
      rw [reconstruct_from_coordinates (eva_108 _ _), ← mk_zero_zero_3, mk_le_mk_iff_3, log_height_le_of_size_bound (some y),
        h_lt_325] at h1
      rcases h1 with h1 | ⟨_, h1⟩
      · exact absurd h1 (lt_irrefl 0)
      · linarith
    have hsum := sum_directional_orders_eq_zero Z a s h
    rw [finsum_eq_sum_of_support_subset _ (s := prime_support_3 a s h) fun d hd => by
      by_contra hn; exact (Function.mem_support.mp hd) (directional_order_vanishes Z a s h d hn)] at hsum
    rw [← Finset.add_sum_erase _ _ (by unfold prime_support_3; exact Finset.mem_insert_self none _)]
      at hsum
    have hpos : 0 ≤ ∑ d ∈ (prime_support_3 a s h).erase none,
        sum_109 (aeval_preserves_congruence (extend_on_option Z a s d) true s (directional_order d) h) := by
      apply Finset.sum_nonneg; intro d hd
      rcases d with _ | y
      · exact absurd rfl (Finset.ne_of_mem_erase hd)
      · exact hdn y
    have : 0 < sum_109 (aeval_preserves_congruence (extend_on_option Z a s none) true s (directional_order (none : padic_neighborhood a s)) h) := by
      show 0 < sum_109 (aeval_preserves_congruence a true s 1 h); linarith
    linarith

def star (p : ℕ) [Fact p.Prime] (l : matrices_over_subring p → matrices_over_subring p) (hl : is_continuous_matrix_operator p l) (Z : Finset (matrices_over_subring p)) (a c : matrices_over_subring p) :
    DirectionalValuationData p (matrices_over_subring p) (assemble_coefficient_data p) (padic_field_derivation p) where
  wei_121 := aeval_preserves_congruence a true (Real.log ‖c‖) 0
  δ0 := det_linear_evaluations_eq_det_mul_det l a
  Dir := padic_neighborhood a (Real.log ‖c‖)
  w d := aeval_preserves_congruence (extend_on_option Z a (Real.log ‖c‖) d) true (Real.log ‖c‖) (directional_order d)
  δ d := det_linear_evaluations_eq_det_mul_det l (extend_on_option Z a (Real.log ‖c‖) d)
  small := (exists_congruent_matrix_approximation p l Z a c).2.1
  sum_compl_eq_zero_1 := (exists_congruent_matrix_approximation p l Z a c).2.2.1
  size d g := (exists_congruent_matrix_approximation p l Z a c).2.2.2.1 _ _ g ((exists_congruent_matrix_approximation p l Z a c).1 d)
  const _ x := (exists_congruent_matrix_approximation p l Z a c).2.2.2.2.1 _ _ x
  scale := (exists_congruent_matrix_approximation p l Z a c).2.2.2.2.2.1
  value := (exists_point_of_directional_bound p Z a c).1
  fin := (exists_point_of_directional_bound p Z a c).2.1
  sum := (exists_point_of_directional_bound p Z a c).2.2.1
  regular := (exists_point_of_directional_bound p Z a c).2.2.2
  mul_vec_projection := weighted_fiber_estimate_of_continuous_operator p l hl a _ 0
  ap _ := weighted_fiber_estimate_of_continuous_operator p l hl _ _ _
  compat d := ⟨_, coordinate_derivative_change_center p l hl a _ _ ((exists_congruent_matrix_approximation p l Z a c).1 d)⟩

def trace_minimizer_condition {p : ℕ} [Fact p.Prime] (b : matrices_over_subring p) (g : assemble_coefficient_data p) : Set ℝ :=
  {σ | ∃ P ∈ ({g.num, g.denom} : Set (matrices_over_subring p)[X]), ∃ Q ∈ ({g.num, g.denom} : Set (matrices_over_subring p)[X]),
    ∃ i j : ℕ, i ≠ j ∧ (ex b P).coeff i ≠ 0 ∧ (ex b Q).coeff j ≠ 0 ∧
      Real.log ‖(ex b P).coeff i‖ + i * σ = Real.log ‖(ex b Q).coeff j‖ + j * σ}

def finite_center_condition {p : ℕ} [Fact p.Prime] (Z : Finset (matrices_over_subring p)) (base : Set (assemble_coefficient_data p)) : Prop :=
  ∀ g ∈ base, g ≠ 0 → ∀ x : matrices_over_subring p, g.num.eval x = 0 ∨ g.denom.eval x = 0 → x ∈ Z

theorem mk_mul_mk_eq_mk_add_1 (x y : ℝ) (k j : ℤ) : mk x k * mk y j = mk (x + y) (k + j) := rfl

theorem inv_mk_eq_neg (x : ℝ) (k : ℤ) : (mk x k)⁻¹ = mk (-x) (-k) := rfl

theorem mk_div_mk_2 (x y : ℝ) (k j : ℤ) : mk x k / mk y j = mk (x - y) (k - j) := by
  rw [div_eq_mul_inv, inv_mk_eq_neg, mk_mul_mk_eq_mk_add_1, ← sub_eq_add_neg, ← sub_eq_add_neg]

theorem mk_real_int_ne_zero (x : ℝ) (k : ℤ) : mk x k ≠ 0 := WithZero.coe_ne_zero

theorem one_eq_mk_zero_2 : (1 : Γ) = mk 0 0 := rfl

theorem mk_le_mk_iff_2 (x y : ℝ) (k j : ℤ) : mk x k ≤ mk y j ↔ x < y ∨ x = y ∧ k ≤ j := by
  unfold mk
  rw [WithZero.coe_le_coe, Multiplicative.ofAdd_le, Prod.Lex.toLex_le_toLex]

theorem mk_lt_mk_iff_3 (x y : ℝ) (k j : ℤ) : mk x k < mk y j ↔ x < y ∨ x = y ∧ k < j := by
  unfold mk
  rw [WithZero.coe_lt_coe, Multiplicative.ofAdd_lt, Prod.Lex.toLex_lt_toLex]

theorem log_mk (x : ℝ) (k : ℤ) : eta_100 (mk x k) = x := by
  unfold eta_100
  split_ifs with h
  · exact absurd h (mk_real_int_ne_zero x k)
  · rfl

theorem neg_lex_second_mk (x : ℝ) (k : ℤ) : sum_109 (mk x k) = -k := by
  unfold sum_109
  split_ifs with h
  · exact absurd h (mk_real_int_ne_zero x k)
  · rfl

theorem coefficient_assembly_eq_exponent {p : ℕ} [Fact p.Prime] (c : matrices_over_subring p) (t : Bool) (s : ℝ) (k : ℤ)
    (P : (matrices_over_subring p)[X]) : aeval_preserves_congruence c t s k (algebraMap (matrices_over_subring p)[X] (assemble_coefficient_data p) P) = exists_uniform_exponent_for_matrix_coefficients c t s k P :=
  Classical.choose_spec (coefficient_specialization_eq p c t s k) P

theorem valuation_eq_num_div_denom_1 {p : ℕ} [Fact p.Prime] (v : Valuation (assemble_coefficient_data p) Γ) (g : assemble_coefficient_data p) :
    v g = v (algebraMap (matrices_over_subring p)[X] (assemble_coefficient_data p) g.num) / v (algebraMap (matrices_over_subring p)[X] (assemble_coefficient_data p) g.denom) := by
  conv_lhs => rw [← RatFunc.num_div_denom g]
  rw [map_div₀]

theorem expansion_comp_sub_eq_self {p : ℕ} [Fact p.Prime] (c : matrices_over_subring p) (P : (matrices_over_subring p)[X]) :
    (ex c P).comp (X - C c) = P := by
  simp [ex, Polynomial.comp_assoc]

theorem centered_expansion_ne_zero {p : ℕ} [Fact p.Prime] (c : matrices_over_subring p) {P : (matrices_over_subring p)[X]} (hP : P ≠ 0) :
    ex c P ≠ 0 := by
  intro h
  apply hP
  rw [← expansion_comp_sub_eq_self c P, h, Polynomial.zero_comp]

theorem exponent_eq_support_sup {p : ℕ} [Fact p.Prime] (c : matrices_over_subring p) (k : ℤ) (P : (matrices_over_subring p)[X]) :
    exists_uniform_exponent_for_matrix_coefficients c false 0 k P = (ex c P).support.sup fun n => mk 0 (k * n) := by
  simp [exists_uniform_exponent_for_matrix_coefficients]

theorem exists_maximal_weight_index {p : ℕ} [Fact p.Prime] (c : matrices_over_subring p) (k : ℤ) {P : (matrices_over_subring p)[X]}
    (hP : P ≠ 0) : ∃ i ∈ (ex c P).support, exists_uniform_exponent_for_matrix_coefficients c false 0 k P = mk 0 (k * i) ∧
      ∀ n ∈ (ex c P).support, k * (n : ℤ) ≤ k * i := by
  rw [exponent_eq_support_sup]
  obtain ⟨i, hi, h⟩ := Finset.exists_mem_eq_sup _
    (Polynomial.support_nonempty.2 (centered_expansion_ne_zero c hP)) (fun n : ℕ => mk 0 (k * n))
  refine ⟨i, hi, h, fun n hn => ?_⟩
  have := Finset.le_sup (f := fun n : ℕ => mk 0 (k * n)) hn
  rw [h, mk_le_mk_iff_2] at this
  rcases this with h1 | h1
  · exact absurd h1 (lt_irrefl _)
  · exact h1.2

theorem expansion_derivative {p : ℕ} [Fact p.Prime] (c : matrices_over_subring p) (P : (matrices_over_subring p)[X]) :
    ex c (derivative P) = derivative (ex c P) := by
  simp [ex, Polynomial.derivative_comp]

theorem trivial_gauss_derivative_bound {p : ℕ} [Fact p.Prime] (c : matrices_over_subring p) (k : ℤ) (P : (matrices_over_subring p)[X]) :
    exists_uniform_exponent_for_matrix_coefficients c false 0 k (derivative P) ≤ exists_uniform_exponent_for_matrix_coefficients c false 0 k P * mk 0 (-k) := by
  rw [exponent_eq_support_sup, exponent_eq_support_sup, expansion_derivative]
  refine Finset.sup_le fun n hn => ?_
  have h1 : n + 1 ∈ (ex c P).support := by
    rw [Polynomial.mem_support_iff] at hn ⊢
    intro h
    apply hn
    rw [Polynomial.coeff_derivative, h, zero_mul]
  have := Finset.le_sup (f := fun n : ℕ => mk 0 (k * n)) h1
  calc mk 0 (k * n) = mk 0 (k * ((n + 1 : ℕ) : ℤ)) * mk 0 (-k) := by
        rw [mk_mul_mk_eq_mk_add_1]
        congr 1
        · ring
        · push_cast
          ring
    _ ≤ _ := mul_le_mul_left this _

theorem local_transform_expansion_coeff {p : ℕ} [Fact p.Prime] (l : matrices_over_subring p → matrices_over_subring p) (c : matrices_over_subring p) (P : (matrices_over_subring p)[X])
    (n : ℕ) : (ex c (transform_local_polynomial l c P)).coeff n = (ex c P).coeff n * l ((ex c P).coeff n) := by
  have : ex c (transform_local_polynomial l c P) = (ex c P).sum fun n x => C (x * l x) * X ^ n := by
    simp [ex, transform_local_polynomial, Polynomial.comp_assoc]
  rw [this, Polynomial.sum_def, Polynomial.finsetSum_coeff]
  simp only [Polynomial.coeff_C_mul_X_pow]
  rw [Finset.sum_ite_eq]
  split_ifs with h
  · rfl
  · rw [Polynomial.notMem_support_iff.1 h, zero_mul]

theorem trivial_gauss_transform_bound {p : ℕ} [Fact p.Prime] (l : matrices_over_subring p → matrices_over_subring p) (c : matrices_over_subring p) (k : ℤ)
    (P : (matrices_over_subring p)[X]) : exists_uniform_exponent_for_matrix_coefficients c false 0 k (transform_local_polynomial l c P) ≤ exists_uniform_exponent_for_matrix_coefficients c false 0 k P := by
  rw [exponent_eq_support_sup, exponent_eq_support_sup]
  refine Finset.sup_mono fun n hn => ?_
  rw [Polynomial.mem_support_iff] at hn ⊢
  intro h
  apply hn
  rw [local_transform_expansion_coeff, h, zero_mul]

theorem valuation_constant_polynomial {p : ℕ} [Fact p.Prime] (x : matrices_over_subring p) :
    algebraMap (matrices_over_subring p) (assemble_coefficient_data p) x = algebraMap (matrices_over_subring p)[X] (assemble_coefficient_data p) (C x) := by
  rw [RatFunc.algebraMap_C, RatFunc.algebraMap_eq_C]

theorem exists_integer_order_at_zero_radius {p : ℕ} [Fact p.Prime] (c : matrices_over_subring p) (k : ℤ) {g : assemble_coefficient_data p} (hg : g ≠ 0) :
    ∃ j : ℤ, aeval_preserves_congruence c false 0 k g = mk 0 j := by
  rw [valuation_eq_num_div_denom_1, coefficient_assembly_eq_exponent, coefficient_assembly_eq_exponent]
  obtain ⟨i, -, hi, -⟩ := exists_maximal_weight_index c k (RatFunc.num_ne_zero hg)
  obtain ⟨j, -, hj, -⟩ := exists_maximal_weight_index c k (RatFunc.denom_ne_zero g)
  exact ⟨_, by rw [hi, hj, mk_div_mk_2, sub_self]⟩

theorem trivial_gauss_log_eq_zero {p : ℕ} [Fact p.Prime] (c : matrices_over_subring p) (k : ℤ) (g : assemble_coefficient_data p) :
    eta_100 (aeval_preserves_congruence c false 0 k g) = 0 := by
  by_cases hg : g = 0
  · rw [hg, map_zero]
    simp [eta_100]
  · obtain ⟨j, hj⟩ := exists_integer_order_at_zero_radius c k hg
    rw [hj, log_mk]

theorem trivial_gauss_constant_order_zero {p : ℕ} [Fact p.Prime] (c : matrices_over_subring p) (k : ℤ) (x : matrices_over_subring p) :
    sum_109 (aeval_preserves_congruence c false 0 k (algebraMap (matrices_over_subring p) (assemble_coefficient_data p) x)) = 0 := by
  by_cases hx : x = 0
  · rw [hx, map_zero, map_zero]
    simp [sum_109]
  · rw [valuation_constant_polynomial, coefficient_assembly_eq_exponent, exponent_eq_support_sup]
    simp [ex, Polynomial.support_C hx, neg_lex_second_mk]

theorem field_derivation_on_polynomial {p : ℕ} [Fact p.Prime] (P : (matrices_over_subring p)[X]) :
    padic_field_derivation p (algebraMap (matrices_over_subring p)[X] (assemble_coefficient_data p) P) = algebraMap (matrices_over_subring p)[X] (assemble_coefficient_data p) (derivative P) :=
  (Classical.choose_spec (derivative_algebra_map p)).2 P

theorem valuation_derivative_le_shift {p : ℕ} [Fact p.Prime] (c : matrices_over_subring p) (k : ℤ) (g : assemble_coefficient_data p) :
    aeval_preserves_congruence c false 0 k (padic_field_derivation p g) ≤ aeval_preserves_congruence c false 0 k g * mk 0 (-k) := by
  have mem_adjoint_orbit_approximation_1 : ∀ P : (matrices_over_subring p)[X], aeval_preserves_congruence c false 0 k (padic_field_derivation p (algebraMap (matrices_over_subring p)[X] (assemble_coefficient_data p) P)) ≤
      aeval_preserves_congruence c false 0 k (algebraMap (matrices_over_subring p)[X] (assemble_coefficient_data p) P) * mk 0 (-k) := by
    intro P
    rw [field_derivation_on_polynomial, coefficient_assembly_eq_exponent, coefficient_assembly_eq_exponent]
    exact trivial_gauss_derivative_bound c k P
  have first_period_eq : aeval_preserves_congruence c false 0 k (algebraMap (matrices_over_subring p)[X] (assemble_coefficient_data p) g.denom) ≠ 0 := by
    rw [Valuation.ne_zero_iff]
    exact RatFunc.algebraMap_ne_zero (RatFunc.denom_ne_zero g)
  conv_lhs => rw [← RatFunc.num_div_denom g]
  conv_rhs => rw [valuation_eq_num_div_denom_1]
  set u := aeval_preserves_congruence c false 0 k
  set N := algebraMap (matrices_over_subring p)[X] (assemble_coefficient_data p) g.num
  set M := algebraMap (matrices_over_subring p)[X] (assemble_coefficient_data p) g.denom
  rw [Derivation.leibniz_div, smul_eq_mul, smul_eq_mul, smul_eq_mul]
  have h1 : u (M * padic_field_derivation p N - N * padic_field_derivation p M) ≤ u M * u N * mk 0 (-k) := by
    refine (Valuation.map_sub u _ _).trans (max_le ?_ ?_)
    · rw [map_mul, mul_assoc]
      exact mul_le_mul_right (mem_adjoint_orbit_approximation_1 _) _
    · rw [map_mul, mul_comm (u M) (u N), mul_assoc]
      exact mul_le_mul_right (mem_adjoint_orbit_approximation_1 _) _
  rw [map_mul, map_pow, map_inv₀]
  calc (u M)⁻¹ ^ 2 * u (M * padic_field_derivation p N - N * padic_field_derivation p M) ≤ (u M)⁻¹ ^ 2 * (u M * u N * mk 0 (-k)) :=
        mul_le_mul_right h1 _
    _ = (u M)⁻¹ * u M * ((u M)⁻¹ * u N * mk 0 (-k)) := by rw [pow_two]; ac_rfl
    _ = u N / u M * mk 0 (-k) := by
      rw [inv_mul_cancel₀ first_period_eq, one_mul, div_eq_mul_inv, mul_comm (u N)]

theorem trivial_gauss_coordinate_derivative_bound {p : ℕ} [Fact p.Prime] (l : matrices_over_subring p → matrices_over_subring p) (c : matrices_over_subring p) (k : ℤ) (g : assemble_coefficient_data p) :
    aeval_preserves_congruence c false 0 k (det_linear_evaluations_eq_det_mul_det l c g) ≤ aeval_preserves_congruence c false 0 k g := by
  have first_period_eq : aeval_preserves_congruence c false 0 k (algebraMap (matrices_over_subring p)[X] (assemble_coefficient_data p) g.denom) ≠ 0 := by
    rw [Valuation.ne_zero_iff]
    exact RatFunc.algebraMap_ne_zero (RatFunc.denom_ne_zero g)
  conv_rhs => rw [valuation_eq_num_div_denom_1]
  unfold det_linear_evaluations_eq_det_mul_det
  set u := aeval_preserves_congruence c false 0 k
  have hd : ∀ P : (matrices_over_subring p)[X], u (algebraMap (matrices_over_subring p)[X] (assemble_coefficient_data p) (transform_local_polynomial l c P)) ≤
      u (algebraMap (matrices_over_subring p)[X] (assemble_coefficient_data p) P) := by
    intro P
    rw [coefficient_assembly_eq_exponent, coefficient_assembly_eq_exponent]
    exact trivial_gauss_transform_bound l c k P
  set N := algebraMap (matrices_over_subring p)[X] (assemble_coefficient_data p) g.num
  set M := algebraMap (matrices_over_subring p)[X] (assemble_coefficient_data p) g.denom
  have h1 : u (M * algebraMap (matrices_over_subring p)[X] (assemble_coefficient_data p) (transform_local_polynomial l c g.num) -
      N * algebraMap (matrices_over_subring p)[X] (assemble_coefficient_data p) (transform_local_polynomial l c g.denom)) ≤ u M * u N := by
    refine (Valuation.map_sub u _ _).trans (max_le ?_ ?_)
    · rw [map_mul]
      exact mul_le_mul_right (hd _) _
    · rw [map_mul, mul_comm (u M) (u N)]
      exact mul_le_mul_right (hd _) _
  rw [map_div₀, map_pow, div_eq_mul_inv]
  calc _ ≤ u M * u N * (u M ^ 2)⁻¹ := mul_le_mul_left h1 _
    _ = (u M)⁻¹ * u M * (u N * (u M)⁻¹) := by rw [pow_two, mul_inv]; ac_rfl
    _ = u N / u M := by rw [inv_mul_cancel₀ first_period_eq, one_mul, div_eq_mul_inv]

theorem mk_zero_le_iff (a b : ℤ) : mk 0 a ≤ mk 0 b ↔ a ≤ b := by
  rw [mk_le_mk_iff_2]
  constructor
  · rintro (h | h)
    · exact absurd h (lt_irrefl _)
    · exact h.2
  · exact fun h => Or.inr ⟨rfl, h⟩

theorem mk_zero_lt_iff (a b : ℤ) : mk 0 a < mk 0 b ↔ a < b := by
  rw [mk_lt_mk_iff_3]
  constructor
  · rintro (h | h)
    · exact absurd h (lt_irrefl _)
    · exact h.2
  · exact fun h => Or.inr ⟨rfl, h⟩

theorem exists_close_constant {p : ℕ} [Fact p.Prime] (c : matrices_over_subring p) {k : ℤ} (hk : k ≠ 0) {g : assemble_coefficient_data p}
    (hg : aeval_preserves_congruence c false 0 k g ≤ 1) :
    ∃ x : matrices_over_subring p, aeval_preserves_congruence c false 0 k (g - algebraMap (matrices_over_subring p) (assemble_coefficient_data p) x) < 1 := by
  obtain ⟨i, hi, h_loc_12217, hmax⟩ := exists_maximal_weight_index c k (RatFunc.denom_ne_zero g)
  have hci : (ex c g.denom).coeff i ≠ 0 := Polynomial.mem_support_iff.1 hi
  refine ⟨(ex c g.num).coeff i / (ex c g.denom).coeff i, ?_⟩
  set x := (ex c g.num).coeff i / (ex c g.denom).coeff i with h_arg_1444
  set R := g.num - C x * g.denom with h_loc_18331
  have hM : algebraMap (matrices_over_subring p)[X] (assemble_coefficient_data p) g.denom ≠ 0 :=
    RatFunc.algebraMap_ne_zero (RatFunc.denom_ne_zero g)
  have hsub : g - algebraMap (matrices_over_subring p) (assemble_coefficient_data p) x =
      algebraMap (matrices_over_subring p)[X] (assemble_coefficient_data p) R / algebraMap (matrices_over_subring p)[X] (assemble_coefficient_data p) g.denom := by
    rw [h_loc_18331, map_sub, map_mul, sub_div, mul_div_assoc, div_self hM, mul_one,
      RatFunc.num_div_denom, valuation_constant_polynomial]
  have hNM : exists_uniform_exponent_for_matrix_coefficients c false 0 k g.num ≤ mk 0 (k * i) := by
    rw [valuation_eq_num_div_denom_1, coefficient_assembly_eq_exponent, coefficient_assembly_eq_exponent, h_loc_12217] at hg
    calc exists_uniform_exponent_for_matrix_coefficients c false 0 k g.num = exists_uniform_exponent_for_matrix_coefficients c false 0 k g.num / mk 0 (k * i) * mk 0 (k * i) := by
          rw [div_mul_cancel₀ _ (mk_real_int_ne_zero _ _)]
      _ ≤ 1 * mk 0 (k * i) := mul_le_mul_left hg _
      _ = _ := one_mul _
  have h_loc_919 : ex c R = ex c g.num - C x * ex c g.denom := by
    simp [h_loc_18331, ex, Polynomial.sub_comp, Polynomial.mul_comp]
  have hlt : ∀ n ∈ (ex c R).support, k * (n : ℤ) < k * i := by
    intro n hn
    rw [Polynomial.mem_support_iff, h_loc_919, Polynomial.coeff_sub, Polynomial.coeff_C_mul] at hn
    have hni : n ≠ i := by
      rintro rfl
      apply hn
      rw [h_arg_1444, div_mul_cancel₀ _ hci, sub_self]
    have hle : k * (n : ℤ) ≤ k * i := by
      by_cases hN : (ex c g.num).coeff n = 0
      · have : (ex c g.denom).coeff n ≠ 0 := by
          intro h
          apply hn
          rw [hN, h, mul_zero, sub_zero]
        exact hmax n (Polynomial.mem_support_iff.2 this)
      · have h1 := Finset.le_sup (f := fun n : ℕ => mk 0 (k * n)) (Polynomial.mem_support_iff.2 hN)
        rw [← exponent_eq_support_sup] at h1
        exact (mk_zero_le_iff _ _).1 (h1.trans hNM)
    refine lt_of_le_of_ne hle fun h => hni ?_
    have := mul_left_cancel₀ hk h
    exact_mod_cast this
  rw [hsub, map_div₀, coefficient_assembly_eq_exponent, coefficient_assembly_eq_exponent, h_loc_12217]
  by_cases hR : R = 0
  · have h0 : exists_uniform_exponent_for_matrix_coefficients c false 0 k 0 = 0 := by simp [exists_uniform_exponent_for_matrix_coefficients, ex]
    rw [hR, h0, zero_div]
    exact zero_lt_one
  · obtain ⟨j, hj, h_loc_9674, -⟩ := exists_maximal_weight_index c k hR
    rw [h_loc_9674, mk_div_mk_2, sub_self, one_eq_mk_zero_2, mk_zero_lt_iff]
    linarith [hlt j hj]

theorem exists_affine_intersection {k : ℤ} (hk : k = 1 ∨ k = -1) {i j : ℕ} (hij : k * (j : ℤ) < k * i)
    (LieStructureConstants h_le_3440 s : ℝ) (h : LieStructureConstants + i * s ≤ h_le_3440 + j * s) :
    ∃ σ : ℝ, LieStructureConstants + i * σ = h_le_3440 + j * σ ∧ (k : ℝ) * s ≤ k * σ := by
  have eva_108 : (i : ℝ) - j ≠ 0 := by
    intro h'
    have : (i : ℤ) = j := by exact_mod_cast sub_eq_zero.1 h'
    rw [this] at hij
    exact lt_irrefl _ hij
  set σ := (h_le_3440 - LieStructureConstants) / ((i : ℝ) - j)
  have hσ : ((i : ℝ) - j) * σ = h_le_3440 - LieStructureConstants := mul_div_cancel₀ _ eva_108
  refine ⟨σ, by linear_combination hσ, ?_⟩
  rcases hk with rfl | rfl
  · have hij' : (j : ℝ) < i := by exact_mod_cast (by linarith : (j : ℤ) < i)
    push_cast
    by_contra hc
    rw [not_le] at hc
    have := mul_lt_mul_of_pos_left (by linarith : σ < s) (by linarith : (0 : ℝ) < i - j)
    linarith
  · have hij' : (i : ℝ) < j := by exact_mod_cast (by linarith : (i : ℤ) < j)
    push_cast
    by_contra hc
    rw [not_le] at hc
    have := mul_lt_mul_of_neg_left (by linarith : s < σ) (by linarith : (i : ℝ) - j < 0)
    linarith

theorem dominant_term_of_no_breakpoint {p : ℕ} [Fact p.Prime] (c : matrices_over_subring p) {k : ℤ} (hk : k = 1 ∨ k = -1) (s : ℝ)
    (g : assemble_coefficient_data p) (automorphy_function_size : ∀ σ ∈ trace_minimizer_condition c g, (k : ℝ) * σ < k * s) {P : (matrices_over_subring p)[X]}
    (hP : P ∈ ({g.num, g.denom} : Set (matrices_over_subring p)[X])) (hP0 : P ≠ 0) :
    ∃ i ∈ (ex c P).support, exists_uniform_exponent_for_matrix_coefficients c false 0 k P = mk 0 (k * i) ∧
      exists_uniform_exponent_for_matrix_coefficients c true s k P = mk (Real.log ‖(ex c P).coeff i‖ + i * s) (k * i) := by
  obtain ⟨i, hi, hu, hmax⟩ := exists_maximal_weight_index c k hP0
  refine ⟨i, hi, hu, ?_⟩
  have hdom : ∀ n ∈ (ex c P).support, n ≠ i →
      Real.log ‖(ex c P).coeff n‖ + n * s < Real.log ‖(ex c P).coeff i‖ + i * s := by
    intro n hn hni
    by_contra hle
    rw [not_lt] at hle
    have hlt : k * (n : ℤ) < k * i :=
      lt_of_le_of_ne (hmax n hn) (fun h => hni (by rcases hk with rfl | rfl <;> omega))
    obtain ⟨σ, hσ, galois_compatibility_of_surjective_hom⟩ := exists_affine_intersection hk hlt _ _ s hle
    have := automorphy_function_size σ ⟨P, hP, P, hP, i, n, fun h => hni h.symm, Polynomial.mem_support_iff.1 hi,
      Polynomial.mem_support_iff.1 hn, hσ⟩
    linarith
  show ((ex c P).support.sup fun n =>
    mk (Real.log ‖(ex c P).coeff n‖ + (n : ℝ) * s) (k * (n : ℤ))) = _
  apply le_antisymm
  · refine Finset.sup_le fun n hn => ?_
    by_cases hni : n = i
    · rw [hni]
    · rw [mk_le_mk_iff_2]
      exact Or.inl (hdom n hn hni)
  · exact Finset.le_sup (f := fun n : ℕ =>
      mk (Real.log ‖(ex c P).coeff n‖ + (n : ℝ) * s) (k * (n : ℤ))) hi

theorem exists_valuation_beyond_breakpoints {p : ℕ} [Fact p.Prime] (l : matrices_over_subring p → matrices_over_subring p) (c : matrices_over_subring p) {k : ℤ}
    (hk : k = 1 ∨ k = -1) (s : ℝ) (T : Set (assemble_coefficient_data p)) (n : ℤ) (hn : n = 1 + k)
    (hT : ∀ g ∈ T, ∀ σ ∈ trace_minimizer_condition c g, (k : ℝ) * σ < k * s) :
    ∃ u : Valuation (assemble_coefficient_data p) Γ, (∀ g, eta_100 (u g) = 0) ∧
      (∀ x : matrices_over_subring p, sum_109 (u (algebraMap (matrices_over_subring p) (assemble_coefficient_data p) x)) = 0) ∧
      (∀ g, padic_field_derivation p g ≠ 0 → (0 ≤ sum_109 (u g) → n ≤ sum_109 (u (padic_field_derivation p g))) ∧
        n - 1 ≤ sum_109 (u (padic_field_derivation p g)) - sum_109 (u g)) ∧
      (∀ g, u (det_linear_evaluations_eq_det_mul_det l c g) ≤ u g) ∧
      ∀ g ∈ T, sum_109 (aeval_preserves_congruence c true s k g) = sum_109 (u g) ∧ (aeval_preserves_congruence c true s k g ≤ 1 → u g ≤ 1) := by
  subst hn
  refine ⟨aeval_preserves_congruence c false 0 k, trivial_gauss_log_eq_zero c k, trivial_gauss_constant_order_zero c k, ?_, trivial_gauss_coordinate_derivative_bound l c k,
    ?_⟩
  · intro g h_loc_2606
    have hg : g ≠ 0 := by
      rintro rfl
      exact h_loc_2606 (map_zero _)
    obtain ⟨j, hj⟩ := exists_integer_order_at_zero_radius c k hg
    obtain ⟨j', hj'⟩ := exists_integer_order_at_zero_radius c k h_loc_2606
    have h1 := valuation_derivative_le_shift c k g
    rw [hj, hj', mk_mul_mk_eq_mk_add_1, zero_add, mk_zero_le_iff] at h1
    refine ⟨fun h0 => ?_, ?_⟩
    · rw [hj, neg_lex_second_mk] at h0
      have hle : aeval_preserves_congruence c false 0 k g ≤ 1 := by
        rw [hj, one_eq_mk_zero_2, mk_zero_le_iff]
        omega
      obtain ⟨x, hx⟩ := exists_close_constant c (by rcases hk with rfl | rfl <;> norm_num) hle
      have hD : padic_field_derivation p (g - algebraMap (matrices_over_subring p) (assemble_coefficient_data p) x) = padic_field_derivation p g := by
        rw [map_sub, Derivation.map_algebraMap, sub_zero]
      have eva_108 : g - algebraMap (matrices_over_subring p) (assemble_coefficient_data p) x ≠ 0 := by
        intro h
        rw [h, map_zero] at hD
        exact h_loc_2606 hD.symm
      obtain ⟨m, hm⟩ := exists_integer_order_at_zero_radius c k eva_108
      have h2 := valuation_derivative_le_shift c k (g - algebraMap (matrices_over_subring p) (assemble_coefficient_data p) x)
      rw [hD, hj', hm, mk_mul_mk_eq_mk_add_1, zero_add, mk_zero_le_iff] at h2
      rw [hm, one_eq_mk_zero_2, mk_zero_lt_iff] at hx
      rw [hj', neg_lex_second_mk]
      omega
    · rw [hj, hj', neg_lex_second_mk, neg_lex_second_mk]
      omega
  · intro g hg
    by_cases symmetric_shear_conjugation : g = 0
    · subst symmetric_shear_conjugation
      simp only [map_zero]
      exact ⟨trivial, fun h => h⟩
    have h_loc_16502 := hT g hg
    obtain ⟨i, hi, hui, hwi⟩ :=
      dominant_term_of_no_breakpoint c hk s g h_loc_16502 (P := g.num) (by simp) (RatFunc.num_ne_zero symmetric_shear_conjugation)
    obtain ⟨j, hj, h_loc_14599, h_loc_4901⟩ :=
      dominant_term_of_no_breakpoint c hk s g h_loc_16502 (P := g.denom) (by simp) (RatFunc.denom_ne_zero g)
    rw [valuation_eq_num_div_denom_1 (aeval_preserves_congruence c true s k), valuation_eq_num_div_denom_1 (aeval_preserves_congruence c false 0 k), coefficient_assembly_eq_exponent,
      coefficient_assembly_eq_exponent, coefficient_assembly_eq_exponent, coefficient_assembly_eq_exponent, hui, h_loc_14599, hwi, h_loc_4901,
      mk_div_mk_2, mk_div_mk_2, neg_lex_second_mk, neg_lex_second_mk]
    refine ⟨rfl, fun hle => ?_⟩
    rw [one_eq_mk_zero_2, mk_le_mk_iff_2] at hle
    rw [sub_self, one_eq_mk_zero_2, mk_zero_le_iff]
    by_contra hlt
    rw [not_le] at hlt
    have hij : k * (j : ℤ) < k * i := by linarith
    have hgt : Real.log ‖(ex c g.denom).coeff j‖ + j * s <
        Real.log ‖(ex c g.num).coeff i‖ + i * s := by
      by_contra h_loc_10168
      rw [not_lt] at h_loc_10168
      obtain ⟨σ, hσ, galois_compatibility_of_surjective_hom⟩ := exists_affine_intersection hk hij _ _ s h_loc_10168
      have eva_108 : i ≠ j := by
        rintro rfl
        exact lt_irrefl _ hij
      have := h_loc_16502 σ ⟨g.num, by simp, g.denom, by simp, i, j, eva_108, Polynomial.mem_support_iff.1 hi,
        Polynomial.mem_support_iff.1 hj, hσ⟩
      linarith
    rcases hle with h | h
    · linarith
    · linarith [h.1]

theorem star_directional_order_estimate (p : ℕ) [Fact p.Prime] (l : matrices_over_subring p → matrices_over_subring p) (hl : is_continuous_matrix_operator p l) (Z : Finset (matrices_over_subring p))
    (a c : matrices_over_subring p) (T : Set (assemble_coefficient_data p)) :
    ((∀ g ∈ T, ∀ σ ∈ trace_minimizer_condition a g, σ < Real.log ‖c‖) →
      (star p l hl Z a c).directional_order_condition T 2 (none : padic_neighborhood a (Real.log ‖c‖))) ∧
    ∀ d : padic_neighborhood a (Real.log ‖c‖), d ≠ none →
      (∀ g ∈ T, ∀ σ ∈ trace_minimizer_condition (extend_on_option Z a (Real.log ‖c‖) d) g, Real.log ‖c‖ < σ) →
      (star p l hl Z a c).directional_order_condition T 0 d := by
  refine ⟨fun h => ?_, ?_⟩
  · exact exists_valuation_beyond_breakpoints l a (Or.inl rfl) _ T 2 (by norm_num) fun g hg σ hσ => by
      have := h g hg σ hσ
      push_cast
      linarith
  · rintro (_ | x) hd h
    · exact absurd rfl hd
    · exact exists_valuation_beyond_breakpoints l _ (Or.inr rfl) _ T 0 (by norm_num) fun g hg σ hσ => by
        have := h g hg σ hσ
        push_cast
        linarith

theorem lex_pair_mul (x y : ℝ) (k j : ℤ) : mk x k * mk y j = mk (x + y) (k + j) := by
  unfold mk
  rw [← WithZero.coe_mul, ← ofAdd_add]
  rfl

theorem mk_inverse_coordinates (x : ℝ) (k : ℤ) : (mk x k)⁻¹ = mk (-x) (-k) := by
  unfold mk
  rw [← WithZero.coe_inv, ← ofAdd_neg]
  rfl

theorem order_mk_2 (x : ℝ) (k : ℤ) : sum_109 (mk x k) = -k := by
  unfold sum_109 mk
  rw [dif_neg WithZero.coe_ne_zero, WithZero.unzero_coe]
  rfl

theorem mk_le_of_lex_le {x y : ℝ} {k j : ℤ} (h : toLex (x, k) ≤ toLex (y, j)) :
    mk x k ≤ mk y j := by
  unfold mk
  exact WithZero.coe_le_coe.mpr (Multiplicative.ofAdd_le.mpr h)

def finite_set_polynomial {p : ℕ} [Fact p.Prime] (Z : Finset (matrices_over_subring p)) : (matrices_over_subring p)[X] := ∏ y ∈ Z, (X - C y)

theorem prod_linear_factors_ne_zero {p : ℕ} [Fact p.Prime] (Z : Finset (matrices_over_subring p)) : finite_set_polynomial Z ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr fun y _ => X_sub_C_ne_zero y

def generated_matrix_algebra {p : ℕ} [Fact p.Prime] (Z : Finset (matrices_over_subring p)) : Subalgebra (matrices_over_subring p) (assemble_coefficient_data p) where
  carrier := {g | ∃ (P : (matrices_over_subring p)[X]) (n : ℕ), g = algebraMap (matrices_over_subring p)[X] (assemble_coefficient_data p) P *
    (algebraMap (matrices_over_subring p)[X] (assemble_coefficient_data p) (finite_set_polynomial Z ^ n))⁻¹}
  mul_mem' := by
    rintro _ _ ⟨P, n, rfl⟩ ⟨P', n', rfl⟩
    exact ⟨P * P', n + n', by simp only [map_mul, map_pow, pow_add, mul_inv]; ring⟩
  add_mem' := by
    rintro _ _ ⟨P, n, rfl⟩ ⟨P', n', rfl⟩
    refine ⟨P * finite_set_polynomial Z ^ n' + P' * finite_set_polynomial Z ^ n, n + n', ?_⟩
    have hq : algebraMap (matrices_over_subring p)[X] (assemble_coefficient_data p) (finite_set_polynomial Z) ≠ 0 :=
      RatFunc.algebraMap_ne_zero (prod_linear_factors_ne_zero Z)
    simp only [map_add, map_mul, map_pow, pow_add]
    field_simp
  zero_mem' := ⟨0, 0, by simp⟩
  one_mem' := ⟨1, 0, by simp⟩
  algebraMap_mem' c := ⟨C c, 0, by
    rw [pow_zero, map_one, inv_one, mul_one, ← Polynomial.algebraMap_eq,
      ← IsScalarTower.algebraMap_apply]⟩

theorem specialized_polynomial_mem {p : ℕ} [Fact p.Prime] (Z : Finset (matrices_over_subring p)) (P : (matrices_over_subring p)[X]) :
    algebraMap (matrices_over_subring p)[X] (assemble_coefficient_data p) P ∈ generated_matrix_algebra Z :=
  ⟨P, 0, by simp⟩

theorem inverse_polynomial_mem_localization {p : ℕ} [Fact p.Prime] (Z : Finset (matrices_over_subring p)) {P : (matrices_over_subring p)[X]} {n : ℕ}
    (hP : P ≠ 0) (h : P ∣ finite_set_polynomial Z ^ n) :
    (algebraMap (matrices_over_subring p)[X] (assemble_coefficient_data p) P)⁻¹ ∈ generated_matrix_algebra Z := by
  obtain ⟨S, hS⟩ := h
  have hS0 : S ≠ 0 := by
    rintro rfl
    rw [mul_zero] at hS
    exact pow_ne_zero n (prod_linear_factors_ne_zero Z) hS
  refine ⟨S, n, ?_⟩
  have h1 := RatFunc.algebraMap_ne_zero hP
  have h2 := RatFunc.algebraMap_ne_zero hS0
  rw [hS, map_mul]
  field_simp

theorem dvd_root_product_pow_card {p : ℕ} [Fact p.Prime] (Z : Finset (matrices_over_subring p)) {P : (matrices_over_subring p)[X]} (hP : P ≠ 0)
    (int_109 : ∀ x, P.eval x = 0 → x ∈ Z) : P ∣ finite_set_polynomial Z ^ Multiset.card P.roots := by
  have key : ∀ s : Multiset (matrices_over_subring p), (∀ a ∈ s, a ∈ Z) →
      (s.map fun a => X - C a).prod ∣ finite_set_polynomial Z ^ Multiset.card s := by
    intro s
    induction s using Multiset.induction_on with
    | empty => intro _; simp
    | cons a s ih =>
      intro hs
      rw [Multiset.map_cons, Multiset.prod_cons, Multiset.card_cons, pow_succ']
      refine mul_dvd_mul ?_ (ih fun b hb => hs b (Multiset.mem_cons_of_mem hb))
      unfold finite_set_polynomial
      exact Finset.dvd_prod_of_mem (fun y => X - C y) (hs a (Multiset.mem_cons.mpr (Or.inl rfl)))
  conv_lhs => rw [← C_leadingCoeff_mul_prod_multiset_X_sub_C (p := P)
    IsAlgClosed.card_roots_eq_natDegree]
  rw [(isUnit_C.mpr (leadingCoeff_ne_zero.mpr hP).isUnit).mul_left_dvd]
  exact key _ fun a ha => int_109 a ((mem_roots hP).mp ha)

theorem base_and_inverse_mem {p : ℕ} [Fact p.Prime] {Z : Finset (matrices_over_subring p)} {base : Set (assemble_coefficient_data p)}
    (hB : finite_center_condition Z base) {g : assemble_coefficient_data p} (hg : g ∈ base) :
    g ∈ generated_matrix_algebra Z ∧ g⁻¹ ∈ generated_matrix_algebra Z := by
  by_cases h0 : g = 0
  · subst h0
    rw [inv_zero]
    exact ⟨zero_mem _, zero_mem _⟩
  have hn : g.num ≠ 0 := fun h => h0 (RatFunc.num_eq_zero_iff.mp h)
  have hd := g.denom_ne_zero
  have hnm := inverse_polynomial_mem_localization Z hn (dvd_root_product_pow_card Z hn fun x hx => hB g hg h0 x (Or.inl hx))
  have hdm := inverse_polynomial_mem_localization Z hd (dvd_root_product_pow_card Z hd fun x hx => hB g hg h0 x (Or.inr hx))
  have e := RatFunc.num_div_denom g
  constructor
  · rw [← e, div_eq_mul_inv]
    exact mul_mem (specialized_polynomial_mem Z _) hdm
  · rw [← e, inv_div, div_eq_mul_inv]
    exact mul_mem (specialized_polynomial_mem Z _) hnm

theorem inverse_denominator_mem {p : ℕ} [Fact p.Prime] (Z : Finset (matrices_over_subring p)) {g : assemble_coefficient_data p}
    (hg : g ∈ generated_matrix_algebra Z) : (algebraMap (matrices_over_subring p)[X] (assemble_coefficient_data p) g.denom)⁻¹ ∈ generated_matrix_algebra Z := by
  obtain ⟨P, n, rfl⟩ := hg
  refine inverse_polynomial_mem_localization Z (n := n) (RatFunc.denom_ne_zero _) ?_
  have := RatFunc.denom_div_dvd P (finite_set_polynomial Z ^ n)
  rwa [div_eq_mul_inv] at this

theorem derivation_mem_1 {p : ℕ} [Fact p.Prime] (Z : Finset (matrices_over_subring p)) {g : assemble_coefficient_data p}
    (hg : g ∈ generated_matrix_algebra Z) : padic_field_derivation p g ∈ generated_matrix_algebra Z := by
  obtain ⟨P, n, rfl⟩ := hg
  have hD : ∀ P : (matrices_over_subring p)[X], padic_field_derivation p (algebraMap (matrices_over_subring p)[X] (assemble_coefficient_data p) P) =
      algebraMap (matrices_over_subring p)[X] (assemble_coefficient_data p) (derivative P) := (Classical.choose_spec (derivative_algebra_map p)).2
  have hu : (algebraMap (matrices_over_subring p)[X] (assemble_coefficient_data p) (finite_set_polynomial Z ^ n))⁻¹ ∈ generated_matrix_algebra Z :=
    ⟨1, n, by simp⟩
  simp only [Derivation.leibniz, Derivation.leibniz_inv, smul_eq_mul, hD]
  exact add_mem (mul_mem (specialized_polynomial_mem Z _) (mul_mem (neg_mem (pow_mem hu 2))
    (specialized_polynomial_mem Z _))) (mul_mem hu (specialized_polynomial_mem Z _))

theorem coordinate_derivative_mem {p : ℕ} [Fact p.Prime] (Z : Finset (matrices_over_subring p)) (l : matrices_over_subring p → matrices_over_subring p) (b : matrices_over_subring p)
    {g : assemble_coefficient_data p} (hg : g ∈ generated_matrix_algebra Z) : det_linear_evaluations_eq_det_mul_det l b g ∈ generated_matrix_algebra Z := by
  have hd := inverse_denominator_mem Z hg
  unfold det_linear_evaluations_eq_det_mul_det
  rw [div_eq_mul_inv, pow_two, mul_inv]
  exact mul_mem (sub_mem (mul_mem (specialized_polynomial_mem Z _) (specialized_polynomial_mem Z _))
    (mul_mem (specialized_polynomial_mem Z _) (specialized_polynomial_mem Z _))) (mul_mem hd hd)

theorem gauss_linear_factor_outside_ball {p : ℕ} [Fact p.Prime] (z y : matrices_over_subring p) (s : ℝ)
    (h : Real.exp s ≤ ‖y - z‖) : exists_uniform_exponent_for_matrix_coefficients z true s (-1) (X - C y) = mk (Real.log ‖z - y‖) 0 := by
  have he : ex z (X - C y) = X + C (z - y) := by
    unfold ex
    rw [sub_comp, X_comp, C_comp, C_sub]
    ring
  have hL : s ≤ Real.log ‖z - y‖ := by
    have := Real.log_le_log (Real.exp_pos s) h
    rwa [Real.log_exp, norm_sub_rev] at this
  have hzy : z - y ≠ 0 := by
    intro h0
    rw [← norm_neg, neg_sub, h0, norm_zero] at h
    exact absurd h (not_le.mpr (Real.exp_pos s))
  unfold exists_uniform_exponent_for_matrix_coefficients
  rw [he]
  apply le_antisymm
  · apply Finset.sup_le
    intro n hn
    rw [mem_support_iff] at hn
    rcases n with _ | _ | n
    · simp
    · simp
      exact mk_le_of_lex_le (Prod.Lex.toLex_le_toLex.mpr
        (hL.lt_or_eq.imp id fun h => ⟨h, by norm_num⟩))
    · exfalso
      apply hn
      simp [coeff_X]
  · have h0 : (0 : ℕ) ∈ (X + C (z - y)).support := by
      rw [mem_support_iff]
      simpa using hzy
    refine le_trans (le_of_eq ?_) (Finset.le_sup h0)
    simp

theorem exists_gauss_value_nonpositive_index {p : ℕ} [Fact p.Prime] (z : matrices_over_subring p) (s : ℝ) {P : (matrices_over_subring p)[X]}
    (hP : P ≠ 0) : ∃ (x : ℝ) (m : ℕ), exists_uniform_exponent_for_matrix_coefficients z true s (-1) P = mk x (-(m : ℤ)) := by
  have eva_108 : (ex z P).support.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty, Ne, support_eq_empty]
    intro h
    unfold ex at h
    rcases comp_eq_zero_iff.mp h with h | ⟨_, h⟩
    · exact hP h
    · have := congrArg natDegree h
      rw [natDegree_X_add_C, natDegree_C] at this
      exact one_ne_zero this
  unfold exists_uniform_exponent_for_matrix_coefficients
  obtain ⟨n, _, hn⟩ := Finset.exists_mem_eq_sup _ eva_108
    (fun n => mk ((if true then Real.log ‖(ex z P).coeff n‖ else 0) + (n : ℝ) * s)
      (-1 * (n : ℤ)))
  exact ⟨_, n, by rw [hn, neg_one_mul]⟩

theorem gauss_power_order_zero {p : ℕ} [Fact p.Prime] (Z : Finset (matrices_over_subring p)) (z : matrices_over_subring p) (s : ℝ)
    (hz : ∀ y ∈ Z, Real.exp s ≤ ‖y - z‖) (n : ℕ) :
    ∃ x : ℝ, aeval_preserves_congruence z true s (-1) (algebraMap (matrices_over_subring p)[X] (assemble_coefficient_data p) (finite_set_polynomial Z ^ n)) = mk x 0 := by
  have wed_100 : ∀ P : (matrices_over_subring p)[X], aeval_preserves_congruence z true s (-1) (algebraMap (matrices_over_subring p)[X] (assemble_coefficient_data p) P) =
      exists_uniform_exponent_for_matrix_coefficients z true s (-1) P := Classical.choose_spec (coefficient_specialization_eq p z true s (-1))
  have h1 : ∃ x : ℝ, aeval_preserves_congruence z true s (-1) (algebraMap (matrices_over_subring p)[X] (assemble_coefficient_data p) (finite_set_polynomial Z)) =
      mk x 0 := by
    unfold finite_set_polynomial
    rw [map_prod, map_prod]
    refine Finset.prod_induction _ (fun γ => ∃ x : ℝ, γ = mk x 0) ?_ ⟨0, ?_⟩ ?_
    · rintro _ _ ⟨x, rfl⟩ ⟨y, rfl⟩
      exact ⟨x + y, by rw [lex_pair_mul, add_zero]⟩
    · rfl
    · intro y hy
      exact ⟨_, (wed_100 _).trans (gauss_linear_factor_outside_ball z y s (hz y hy))⟩
  obtain ⟨x, hx⟩ := h1
  rw [map_pow, map_pow, hx]
  clear hx
  induction n with
  | zero => exact ⟨0, rfl⟩
  | succ n ih =>
    obtain ⟨y, hy⟩ := ih
    exact ⟨y + x, by rw [pow_succ, hy, lex_pair_mul, add_zero]⟩

theorem gauss_order_nonnegative {p : ℕ} [Fact p.Prime] (Z : Finset (matrices_over_subring p)) (z : matrices_over_subring p) (s : ℝ)
    (hz : ∀ y ∈ Z, Real.exp s ≤ ‖y - z‖) {g : assemble_coefficient_data p} (hg : g ∈ generated_matrix_algebra Z) :
    0 ≤ sum_109 (aeval_preserves_congruence z true s (-1) g) := by
  obtain ⟨P, n, rfl⟩ := hg
  by_cases hP : P = 0
  · subst hP
    simp [sum_109]
  have wed_100 : ∀ P : (matrices_over_subring p)[X], aeval_preserves_congruence z true s (-1) (algebraMap (matrices_over_subring p)[X] (assemble_coefficient_data p) P) =
      exists_uniform_exponent_for_matrix_coefficients z true s (-1) P := Classical.choose_spec (coefficient_specialization_eq p z true s (-1))
  obtain ⟨x, m, hx⟩ := exists_gauss_value_nonpositive_index z s hP
  obtain ⟨y, hy⟩ := gauss_power_order_zero Z z s hz n
  rw [map_mul, map_inv₀, hy, wed_100, hx, mk_inverse_coordinates, lex_pair_mul, order_mk_2]
  simp

theorem closed_ball_center_condition (p : ℕ) [Fact p.Prime] (l : matrices_over_subring p → matrices_over_subring p) (hl : is_continuous_matrix_operator p l) (Z : Finset (matrices_over_subring p))
    (base : Set (assemble_coefficient_data p)) (hB : finite_center_condition Z base) (a c : matrices_over_subring p)
    (z : {x : matrices_over_subring p // ‖x - a‖ ≤ Real.exp (Real.log ‖c‖) ∧ binary_form_eq_sum_monomials (Real.log ‖c‖) x = x})
    (hz : ∀ y ∈ Z, Real.exp (Real.log ‖c‖) ≤ ‖y - z.1‖) :
    (star p l hl Z a c).IndependentTriple base (some z : padic_neighborhood a (Real.log ‖c‖)) := by
  have hc : extend_on_option Z a (Real.log ‖c‖) (some z) = z.1 := by
    show finite_matrix_transform Z _ z.1 = z.1
    unfold finite_matrix_transform
    rw [if_neg]
    rintro ⟨y, hy, hlt⟩
    exact absurd (hz y hy) (not_le.mpr hlt)
  refine ⟨generated_matrix_algebra Z, fun g hg => base_and_inverse_mem hB hg,
    fun g hg => ⟨derivation_mem_1 Z hg, coordinate_derivative_mem Z l (extend_on_option Z a (Real.log ‖c‖) (some z)) hg, ?_⟩⟩
  show 0 ≤ sum_109 (aeval_preserves_congruence (extend_on_option Z a (Real.log ‖c‖) (some z)) true (Real.log ‖c‖) (-1) g)
  rw [hc]
  exact gauss_order_nonnegative Z z.1 _ hz hg

def Num_100 (p : ℕ) [Fact p.Prime] (Z : Finset (matrices_over_subring p)) (T : matrices_over_subring p → Set (assemble_coefficient_data p)) (m : ℕ)
    (inv_product_pos_and_le_inv_mul_pow : ℕ → matrices_over_subring p) : Prop :=
  0 ∈ Z ∧ (∀ j ≤ m, inv_product_pos_and_le_inv_mul_pow j ≠ 0) ∧ (∀ j < m, ‖inv_product_pos_and_le_inv_mul_pow (j + 1)‖ < ‖inv_product_pos_and_le_inv_mul_pow j‖) ∧
  (∀ a ∈ Z, ∀ b ∈ Z, a ≠ b → ‖inv_product_pos_and_le_inv_mul_pow m‖ < ‖a - b‖ ∧ ‖a - b‖ < ‖inv_product_pos_and_le_inv_mul_pow 0‖ ∧ ∃ j ≤ m, ‖inv_product_pos_and_le_inv_mul_pow j‖ = ‖a - b‖) ∧
  ∀ b ∈ Z, ∀ g ∈ T b, ∀ σ ∈ trace_minimizer_condition b g, Real.log ‖inv_product_pos_and_le_inv_mul_pow m‖ < σ ∧ σ < Real.log ‖inv_product_pos_and_le_inv_mul_pow 0‖ ∧
    ∀ j < m, ¬ (Real.log ‖inv_product_pos_and_le_inv_mul_pow (j + 1)‖ < σ ∧ σ < Real.log ‖inv_product_pos_and_le_inv_mul_pow j‖)

theorem exists_element_norm_eq_exp {p : ℕ} [Fact p.Prime] {a b : matrices_over_subring p} (ha : a ≠ 0) (hb : b ≠ 0) {n : ℕ}
    (hn : 0 < n) {σ : ℝ} (h : (n : ℝ) * σ = Real.log ‖a‖ - Real.log ‖b‖) :
    ∃ x : matrices_over_subring p, x ≠ 0 ∧ ‖x‖ = Real.exp σ := by
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_pow_nat_eq (a / b) hn
  have h_loc_8439 : z ≠ 0 := by
    rintro rfl
    rw [zero_pow hn.ne'] at hz
    exact div_ne_zero ha hb hz.symm
  refine ⟨z, h_loc_8439, ?_⟩
  have h1 : ‖z‖ ^ n = Real.exp σ ^ n := by
    rw [← norm_pow, hz, norm_div, ← Real.exp_nat_mul, h, Real.exp_sub,
      Real.exp_log (norm_pos_iff.2 ha), Real.exp_log (norm_pos_iff.2 hb)]
  exact (pow_left_inj₀ (norm_nonneg _) (Real.exp_pos _).le hn.ne').1 h1

theorem exists_norm_of_critical_radius {p : ℕ} [Fact p.Prime] (b : matrices_over_subring p) (g : assemble_coefficient_data p) {σ : ℝ}
    (hσ : σ ∈ trace_minimizer_condition b g) : ∃ x : matrices_over_subring p, x ≠ 0 ∧ ‖x‖ = Real.exp σ := by
  obtain ⟨P, -, Q, -, i, j, hij, hi, hj, h⟩ := hσ
  rcases lt_or_gt_of_ne hij with hlt | hlt
  · refine exists_element_norm_eq_exp hi hj (Nat.sub_pos_of_lt hlt) ?_
    rw [Nat.cast_sub hlt.le]
    linear_combination -h
  · refine exists_element_norm_eq_exp hj hi (Nat.sub_pos_of_lt hlt) ?_
    rw [Nat.cast_sub hlt.le]
    linear_combination h

theorem finite_critical_radii {p : ℕ} [Fact p.Prime] (b : matrices_over_subring p) (g : assemble_coefficient_data p) :
    (trace_minimizer_condition b g).Finite := by
  set M := max (ex b g.num).natDegree (ex b g.denom).natDegree
  have hS : ({g.num, g.denom} : Set (matrices_over_subring p)[X]).Finite := Set.toFinite _
  refine (((hS.prod hS).prod ((Set.finite_Iic M).prod (Set.finite_Iic M))).image
    (fun q => (Real.log ‖(ex b q.1.2).coeff q.2.2‖ - Real.log ‖(ex b q.1.1).coeff q.2.1‖) /
      ((q.2.1 : ℝ) - q.2.2))).subset ?_
  rintro σ ⟨P, hP, Q, hQ, i, j, hij, hi, hj, h⟩
  have hM : ∀ R ∈ ({g.num, g.denom} : Set (matrices_over_subring p)[X]), (ex b R).natDegree ≤ M := by
    rintro R (rfl | rfl)
    · exact le_max_left _ _
    · exact le_max_right _ _
  refine ⟨((P, Q), (i, j)), ⟨⟨hP, hQ⟩, (le_natDegree_of_ne_zero hi).trans (hM P hP),
    (le_natDegree_of_ne_zero hj).trans (hM Q hQ)⟩, ?_⟩
  have eva_108 : (i : ℝ) - j ≠ 0 := sub_ne_zero.2 (Nat.cast_injective.ne hij)
  show (Real.log ‖(ex b Q).coeff j‖ - Real.log ‖(ex b P).coeff i‖) / ((i : ℝ) - j) = σ
  rw [div_eq_iff eva_108]
  linear_combination -h

theorem exists_decreasing_norm_sequence {p : ℕ} [Fact p.Prime] (W : Finset ℝ) (eva_108 : W.Nonempty)
    (hW : ∀ w ∈ W, ∃ x : matrices_over_subring p, x ≠ 0 ∧ ‖x‖ = w) :
    ∃ (m : ℕ) (inv_product_pos_and_le_inv_mul_pow : ℕ → matrices_over_subring p), (∀ j ≤ m, inv_product_pos_and_le_inv_mul_pow j ≠ 0) ∧
      (∀ i j, i < j → j ≤ m → ‖inv_product_pos_and_le_inv_mul_pow j‖ < ‖inv_product_pos_and_le_inv_mul_pow i‖) ∧ (∀ j ≤ m, ‖inv_product_pos_and_le_inv_mul_pow j‖ ∈ W) ∧
      ∀ w ∈ W, ∃ j ≤ m, ‖inv_product_pos_and_le_inv_mul_pow j‖ = w := by
  revert eva_108 hW
  refine Finset.induction_on_max W (fun h => absurd h Finset.not_nonempty_empty) ?_
  intro a s is_unit_of_invertible_change ih _ hW
  obtain ⟨x, hx0, hx⟩ := hW a (Finset.mem_insert_self a s)
  rcases s.eq_empty_or_nonempty with rfl | hs
  · refine ⟨0, fun _ => x, fun _ _ => hx0, fun i j hij hj => by omega, ?_, ?_⟩
    · intro j _
      rw [hx]
      exact Finset.mem_insert_self a _
    · intro w hw
      have hwa : w = a := by simpa using hw
      exact ⟨0, le_rfl, hx.trans hwa.symm⟩
  · obtain ⟨m, inv_product_pos_and_le_inv_mul_pow, h0, hlt, hmem, szp_100⟩ :=
      ih hs (fun w hw => hW w (Finset.mem_insert_of_mem hw))
    refine ⟨m + 1, fun j => match j with | 0 => x | k + 1 => inv_product_pos_and_le_inv_mul_pow k, ?_, ?_, ?_, ?_⟩
    · intro j hj
      cases j with
      | zero => exact hx0
      | succ k => exact h0 k (by omega)
    · intro i j hij hj
      cases j with
      | zero => omega
      | succ k =>
        cases i with
        | zero =>
          show ‖inv_product_pos_and_le_inv_mul_pow k‖ < ‖x‖
          rw [hx]
          exact is_unit_of_invertible_change _ (hmem k (by omega))
        | succ i => exact hlt i k (by omega) (by omega)
    · intro j hj
      cases j with
      | zero =>
        show ‖x‖ ∈ insert a s
        rw [hx]
        exact Finset.mem_insert_self a s
      | succ k => exact Finset.mem_insert_of_mem (hmem k (by omega))
    · intro w hw
      rcases Finset.mem_insert.1 hw with rfl | hw
      · exact ⟨0, Nat.zero_le _, hx⟩
      · obtain ⟨j, hj, e⟩ := szp_100 w hw
        exact ⟨j + 1, by omega, e⟩

theorem exists_prime_power_window_2 (p : ℕ) [Fact p.Prime] (base : Set (assemble_coefficient_data p)) (T : matrices_over_subring p → Set (assemble_coefficient_data p))
    (hb : base.Finite) (hT : ∀ b, (T b).Finite) :
    ∃ (Z : Finset (matrices_over_subring p)) (m : ℕ) (inv_product_pos_and_le_inv_mul_pow : ℕ → matrices_over_subring p), finite_center_condition Z base ∧ Num_100 p Z T m inv_product_pos_and_le_inv_mul_pow := by
  let Z : Finset (matrices_over_subring p) := insert 0
    (hb.toFinset.biUnion fun g => g.num.roots.toFinset ∪ g.denom.roots.toFinset)
  have int_109 : finite_center_condition Z base := by
    intro g hg hg0 x hx
    refine Finset.mem_insert_of_mem (Finset.mem_biUnion.2 ⟨g, hb.mem_toFinset.2 hg, ?_⟩)
    rcases hx with hx | hx
    · exact Finset.mem_union_left _
        (Multiset.mem_toFinset.2 ((mem_roots (RatFunc.num_ne_zero hg0)).2 hx))
    · exact Finset.mem_union_right _
        (Multiset.mem_toFinset.2 ((mem_roots (RatFunc.denom_ne_zero g)).2 hx))
  let S : Set ℝ := ((fun q : matrices_over_subring p × matrices_over_subring p => ‖q.1 - q.2‖) ''
      (((Z : Set (matrices_over_subring p)) ×ˢ (Z : Set (matrices_over_subring p))) ∩ {q | q.1 ≠ q.2})) ∪
    ⋃ b ∈ (Z : Set (matrices_over_subring p)), ⋃ g ∈ T b, Real.exp '' trace_minimizer_condition b g
  have h_finite_53 : S.Finite := by
    refine Set.Finite.union
      ((((Z.finite_toSet).prod Z.finite_toSet).inter_of_left _).image _) ?_
    exact Z.finite_toSet.biUnion fun b _ =>
      (hT b).biUnion fun g _ => (finite_critical_radii b g).image _
  have h_lt_1189 : ∀ w ∈ S, ∃ x : matrices_over_subring p, x ≠ 0 ∧ ‖x‖ = w := by
    rintro w (⟨q, ⟨-, hq⟩, rfl⟩ | hw)
    · exact ⟨q.1 - q.2, sub_ne_zero.2 hq, rfl⟩
    · simp only [Set.mem_iUnion] at hw
      obtain ⟨b, -, g, -, σ, hσ, rfl⟩ := hw
      exact exists_norm_of_critical_radius b g hσ
  obtain ⟨M, hM⟩ := h_finite_53.bddAbove
  obtain ⟨M', hM'⟩ := (h_finite_53.image fun w => w⁻¹).bddAbove
  obtain ⟨matrix_lattice_of_coprime_level, hxt⟩ := NormedField.exists_lt_norm (matrices_over_subring p) (max (max M M') 0)
  have h_ne_zero_544 : 0 < ‖matrix_lattice_of_coprime_level‖ := lt_of_le_of_lt (le_max_right _ _) hxt
  have h_ne_zero_1259 : matrix_lattice_of_coprime_level ≠ 0 := norm_pos_iff.1 h_ne_zero_544
  have h_loc_10126 : ∀ w ∈ S, 0 < w := fun w hw => by
    obtain ⟨x, hx0, rfl⟩ := h_lt_1189 w hw
    exact norm_pos_iff.2 hx0
  have height_linear_forms_le : ∀ w ∈ S, w < ‖matrix_lattice_of_coprime_level‖ := fun w hw =>
    lt_of_le_of_lt ((hM hw).trans ((le_max_left _ _).trans (le_max_left _ _))) hxt
  have h_loc_3218 : ∀ w ∈ S, ‖matrix_lattice_of_coprime_level⁻¹‖ < w := fun w hw => by
    rw [norm_inv, inv_lt_comm₀ h_ne_zero_544 (h_loc_10126 w hw)]
    exact lt_of_le_of_lt ((hM' ⟨w, hw, rfl⟩).trans ((le_max_right _ _).trans (le_max_left _ _)))
      hxt
  let W : Finset ℝ := insert ‖matrix_lattice_of_coprime_level‖ (insert ‖matrix_lattice_of_coprime_level⁻¹‖ h_finite_53.toFinset)
  have h_mem_1344 : ∀ w ∈ S, w ∈ W := fun w hw =>
    Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (h_finite_53.mem_toFinset.2 hw))
  have hWr : ∀ w ∈ W, ∃ x : matrices_over_subring p, x ≠ 0 ∧ ‖x‖ = w := by
    intro w hw
    rcases Finset.mem_insert.1 hw with rfl | hw
    · exact ⟨matrix_lattice_of_coprime_level, h_ne_zero_1259, rfl⟩
    rcases Finset.mem_insert.1 hw with rfl | hw
    · exact ⟨matrix_lattice_of_coprime_level⁻¹, inv_ne_zero h_ne_zero_1259, rfl⟩
    exact h_lt_1189 w (h_finite_53.mem_toFinset.1 hw)
  obtain ⟨m, inv_product_pos_and_le_inv_mul_pow, h0, hlt, -, szp_100⟩ :=
    exists_decreasing_norm_sequence W ⟨_, Finset.mem_insert_self _ _⟩ hWr
  have hanti : ∀ i j, i ≤ j → j ≤ m → ‖inv_product_pos_and_le_inv_mul_pow j‖ ≤ ‖inv_product_pos_and_le_inv_mul_pow i‖ := by
    intro i j hij hj
    rcases hij.lt_or_eq with h | rfl
    · exact (hlt i j h hj).le
    · exact le_rfl
  have hpos : ∀ k ≤ m, 0 < ‖inv_product_pos_and_le_inv_mul_pow k‖ := fun k hk => norm_pos_iff.2 (h0 k hk)
  obtain ⟨tendsto_diagonal_of_uniform, h_loc_6798, exists_unique_adic_variable_lift⟩ := szp_100 _ (Finset.mem_insert_self _ _)
  obtain ⟨analytic_bound_of_sum, h_loc_6251, antilinear_part_eq⟩ :=
    szp_100 _ (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
  have htop : ∀ w ∈ S, w < ‖inv_product_pos_and_le_inv_mul_pow 0‖ := fun w hw =>
    lt_of_lt_of_le (exists_unique_adic_variable_lift ▸ height_linear_forms_le w hw) (hanti 0 tendsto_diagonal_of_uniform (Nat.zero_le _) h_loc_6798)
  have hbot : ∀ w ∈ S, ‖inv_product_pos_and_le_inv_mul_pow m‖ < w := fun w hw =>
    lt_of_le_of_lt (hanti analytic_bound_of_sum m h_loc_6251 le_rfl) (antilinear_part_eq ▸ h_loc_3218 w hw)
  refine ⟨Z, m, inv_product_pos_and_le_inv_mul_pow, int_109, Finset.mem_insert_self 0 _, h0,
    fun j hj => hlt j (j + 1) (Nat.lt_succ_self j) hj, ?_, ?_⟩
  · intro a ha b hb' hab
    have hw : ‖a - b‖ ∈ S := Or.inl ⟨(a, b), ⟨⟨ha, hb'⟩, hab⟩, rfl⟩
    obtain ⟨j, hj, e⟩ := szp_100 _ (h_mem_1344 _ hw)
    exact ⟨hbot _ hw, htop _ hw, j, hj, e⟩
  · intro b h_le_6652 g hg σ hσ
    have hw : Real.exp σ ∈ S := by
      refine Or.inr ?_
      simp only [Set.mem_iUnion]
      exact ⟨b, h_le_6652, g, hg, σ, hσ, rfl⟩
    obtain ⟨j, hj, e⟩ := szp_100 _ (h_mem_1344 _ hw)
    have h_ne_zero_124 : σ = Real.log ‖inv_product_pos_and_le_inv_mul_pow j‖ := by rw [e, Real.log_exp]
    refine ⟨(Real.log_lt_iff_lt_exp (hpos m le_rfl)).2 (hbot _ hw),
      (Real.lt_log_iff_exp_lt (hpos 0 (Nat.zero_le _))).2 (htop _ hw), ?_⟩
    rintro k hk ⟨h1, h2⟩
    rw [h_ne_zero_124] at h1 h2
    have h_loc_21736 := (Real.log_lt_log_iff (hpos _ hk) (hpos j hj)).1 h1
    have h2' := (Real.log_lt_log_iff (hpos j hj) (hpos k hk.le)).1 h2
    rcases le_or_gt j k with hjk | hjk
    · exact absurd (hanti j k hjk hk.le) (not_le.2 h2')
    · exact absurd (hanti (k + 1) j hjk hj) (not_le.2 h_loc_21736)

def matrix_path {p : ℕ} [Fact p.Prime] (Z : Finset (matrices_over_subring p)) (s : ℝ) (b : matrices_over_subring p) : matrices_over_subring p :=
  Classical.epsilon fun y => y ∈ Z ∧ ‖y - b‖ ≤ Real.exp s

theorem exists_adic_ultraproduct_field {p : ℕ} [Fact p.Prime] (x y : matrices_over_subring p) : ‖x + y‖ ≤ max ‖x‖ ‖y‖ :=
  PadicAlgCl.isNonarchimedean p x y

theorem representative_mem_and_dist_le {p : ℕ} [Fact p.Prime] {Z : Finset (matrices_over_subring p)} (s : ℝ) {b : matrices_over_subring p} (h : b ∈ Z) :
    matrix_path Z s b ∈ Z ∧ ‖matrix_path Z s b - b‖ ≤ Real.exp s :=
  Classical.epsilon_spec (p := fun y => y ∈ Z ∧ ‖y - b‖ ≤ Real.exp s)
    ⟨b, h, by simpa using (Real.exp_pos s).le⟩

theorem ball_centers_eq_of_dist_le {p : ℕ} [Fact p.Prime] (Z : Finset (matrices_over_subring p)) (s : ℝ) {b b' : matrices_over_subring p}
    (h : ‖b - b'‖ ≤ Real.exp s) : matrix_path Z s b = matrix_path Z s b' := by
  unfold matrix_path
  congr 1
  funext y
  apply propext
  constructor
  · rintro ⟨hy, h1⟩
    refine ⟨hy, ?_⟩
    have := exists_adic_ultraproduct_field (y - b) (b - b')
    rw [sub_add_sub_cancel] at this
    exact this.trans (max_le h1 h)
  · rintro ⟨hy, h1⟩
    refine ⟨hy, ?_⟩
    have := exists_adic_ultraproduct_field (y - b') (b' - b)
    rw [sub_add_sub_cancel, ← norm_neg (b' - b), neg_sub] at this
    exact this.trans (max_le h1 h)

def linear_projection_condition {p : ℕ} [Fact p.Prime] (Z : Finset (matrices_over_subring p)) (m : ℕ) (inv_product_pos_and_le_inv_mul_pow : ℕ → matrices_over_subring p) : Type :=
  {x : ℕ × matrices_over_subring p // x.1 ≤ m ∧ x.2 ∈ Z ∧ matrix_path Z (Real.log ‖inv_product_pos_and_le_inv_mul_pow x.1‖) x.2 = x.2}

def finite_cover_of_zero_mem {p : ℕ} [Fact p.Prime] (Z : Finset (matrices_over_subring p)) (m : ℕ) (inv_product_pos_and_le_inv_mul_pow : ℕ → matrices_over_subring p) (h0 : (0 : matrices_over_subring p) ∈ Z) :
    linear_projection_condition Z m inv_product_pos_and_le_inv_mul_pow :=
  ⟨(0, matrix_path Z (Real.log ‖inv_product_pos_and_le_inv_mul_pow 0‖) 0), Nat.zero_le _, (representative_mem_and_dist_le _ h0).1,
    ball_centers_eq_of_dist_le Z _ (representative_mem_and_dist_le _ h0).2⟩

def matrix_directional_valuation_data (p : ℕ) [Fact p.Prime] (l : matrices_over_subring p → matrices_over_subring p) (hl : is_continuous_matrix_operator p l) (Z : Finset (matrices_over_subring p)) (m : ℕ)
    (inv_product_pos_and_le_inv_mul_pow : ℕ → matrices_over_subring p) (x : linear_projection_condition Z m inv_product_pos_and_le_inv_mul_pow) : DirectionalValuationData p (matrices_over_subring p) (assemble_coefficient_data p) (padic_field_derivation p) :=
  star p l hl Z x.1.2 (inv_product_pos_and_le_inv_mul_pow x.1.1)

def projection_point_condition {p : ℕ} [Fact p.Prime] {Z : Finset (matrices_over_subring p)} {m : ℕ} {inv_product_pos_and_le_inv_mul_pow : ℕ → matrices_over_subring p} (x : linear_projection_condition Z m inv_product_pos_and_le_inv_mul_pow)
    (d : padic_neighborhood x.1.2 (Real.log ‖inv_product_pos_and_le_inv_mul_pow x.1.1‖)) (y : linear_projection_condition Z m inv_product_pos_and_le_inv_mul_pow) : Prop :=
  y.1.1 = x.1.1 + 1 ∧ ∃ z, d = some z ∧ ‖z.1 - y.1.2‖ < ‖inv_product_pos_and_le_inv_mul_pow x.1.1‖

def directional_continuity_condition (p : ℕ) [Fact p.Prime] (l : matrices_over_subring p → matrices_over_subring p) (hl : is_continuous_matrix_operator p l) (Z : Finset (matrices_over_subring p)) (m : ℕ)
    (inv_product_pos_and_le_inv_mul_pow : ℕ → matrices_over_subring p) (e e' : Σ x : linear_projection_condition Z m inv_product_pos_and_le_inv_mul_pow, (matrix_directional_valuation_data p l hl Z m inv_product_pos_and_le_inv_mul_pow x).Dir) : Prop :=
  (projection_point_condition e.1 e.2 e'.1 ∧ e'.2 = none) ∨ (projection_point_condition e'.1 e'.2 e.1 ∧ e.2 = none)

theorem representative_approximation {p : ℕ} [Fact p.Prime] (s : ℝ) (x : matrices_over_subring p) :
    ‖binary_form_eq_sum_monomials s x - x‖ < Real.exp s :=
  Classical.epsilon_spec (p := fun y => ‖y - x‖ < Real.exp s)
    ⟨x, by simpa using Real.exp_pos s⟩

theorem representative_eq_of_close {p : ℕ} [Fact p.Prime] (s : ℝ) {x y : matrices_over_subring p}
    (h : ‖y - x‖ < Real.exp s) : binary_form_eq_sum_monomials s y = binary_form_eq_sum_monomials s x := by
  unfold binary_form_eq_sum_monomials
  congr 1
  funext w
  apply propext
  constructor
  · intro hw
    have := exists_adic_ultraproduct_field (w - y) (y - x)
    rw [sub_add_sub_cancel] at this
    exact lt_of_le_of_lt this (max_lt hw h)
  · intro hw
    have := exists_adic_ultraproduct_field (w - x) (x - y)
    rw [sub_add_sub_cancel, ← norm_neg (x - y), neg_sub] at this
    exact lt_of_le_of_lt this (max_lt hw h)

theorem representative_idempotent {p : ℕ} [Fact p.Prime] (s : ℝ) (x : matrices_over_subring p) :
    binary_form_eq_sum_monomials s (binary_form_eq_sum_monomials s x) = binary_form_eq_sum_monomials s x :=
  representative_eq_of_close s (representative_approximation s x)

theorem prime_power_sequence_condition (p : ℕ) [Fact p.Prime] (l : matrices_over_subring p → matrices_over_subring p) (hl : is_continuous_matrix_operator p l) (base : Set (assemble_coefficient_data p))
    (valuation_monomial_lt_comparison : (assemble_coefficient_data p → assemble_coefficient_data p) → Set (assemble_coefficient_data p)) (Z : Finset (matrices_over_subring p)) (m : ℕ) (inv_product_pos_and_le_inv_mul_pow : ℕ → matrices_over_subring p)
    (hG : Num_100 p Z (fun b => valuation_monomial_lt_comparison (det_linear_evaluations_eq_det_mul_det l b)) m inv_product_pos_and_le_inv_mul_pow) (hB : finite_center_condition Z base) (x : linear_projection_condition Z m inv_product_pos_and_le_inv_mul_pow)
    (d : (matrix_directional_valuation_data p l hl Z m inv_product_pos_and_le_inv_mul_pow x).Dir) :
    (∃ e', directional_continuity_condition p l hl Z m inv_product_pos_and_le_inv_mul_pow ⟨x, d⟩ e') ∨ (matrix_directional_valuation_data p l hl Z m inv_product_pos_and_le_inv_mul_pow x).IndependentTriple base d ∨
      ∃ n : ℤ, 0 ≤ n ∧ (matrix_directional_valuation_data p l hl Z m inv_product_pos_and_le_inv_mul_pow x).directional_order_condition (valuation_monomial_lt_comparison ((matrix_directional_valuation_data p l hl Z m inv_product_pos_and_le_inv_mul_pow x).δ d)) n d := by
  obtain ⟨⟨j, a⟩, hj, ha, hca⟩ := x
  have hr : ∀ i ≤ m, Real.exp (Real.log ‖inv_product_pos_and_le_inv_mul_pow i‖) = ‖inv_product_pos_and_le_inv_mul_pow i‖ := fun i hi =>
    Real.exp_log (norm_pos_iff.mpr (hG.2.1 i hi))
  change padic_neighborhood a (Real.log ‖inv_product_pos_and_le_inv_mul_pow j‖) at d
  rcases d with _ | z
  · rcases j with _ | j
    · right; right
      refine ⟨2, by norm_num, ?_⟩
      exact (star_directional_order_estimate p l hl Z a (inv_product_pos_and_le_inv_mul_pow 0) _).1
        (fun g hg σ hσ => (hG.2.2.2.2 a ha g hg σ hσ).2.1)
    · left
      have h1 : ‖binary_form_eq_sum_monomials (Real.log ‖inv_product_pos_and_le_inv_mul_pow j‖) a - matrix_path Z (Real.log ‖inv_product_pos_and_le_inv_mul_pow j‖) a‖ ≤
          Real.exp (Real.log ‖inv_product_pos_and_le_inv_mul_pow j‖) := by
        have := exists_adic_ultraproduct_field (binary_form_eq_sum_monomials (Real.log ‖inv_product_pos_and_le_inv_mul_pow j‖) a - a) (a - matrix_path Z (Real.log ‖inv_product_pos_and_le_inv_mul_pow j‖) a)
        rw [sub_add_sub_cancel, ← norm_neg (a - _), neg_sub] at this
        exact this.trans (max_le (representative_approximation _ a).le (representative_mem_and_dist_le _ ha).2)
      refine ⟨⟨⟨(j, matrix_path Z (Real.log ‖inv_product_pos_and_le_inv_mul_pow j‖) a), by omega, (representative_mem_and_dist_le _ ha).1,
        ball_centers_eq_of_dist_le Z _ (representative_mem_and_dist_le _ ha).2⟩,
        (some ⟨binary_form_eq_sum_monomials (Real.log ‖inv_product_pos_and_le_inv_mul_pow j‖) a, h1, representative_idempotent _ a⟩ :
          padic_neighborhood (matrix_path Z (Real.log ‖inv_product_pos_and_le_inv_mul_pow j‖) a) (Real.log ‖inv_product_pos_and_le_inv_mul_pow j‖))⟩, ?_⟩
      refine Or.inr ⟨⟨rfl, _, rfl, ?_⟩, rfl⟩
      have := representative_approximation (Real.log ‖inv_product_pos_and_le_inv_mul_pow j‖) a
      rwa [hr j (by omega)] at this
  · by_cases hb : ∃ y ∈ Z, ‖y - z.1‖ < Real.exp (Real.log ‖inv_product_pos_and_le_inv_mul_pow j‖)
    · obtain ⟨b, h_le_6652, hbz⟩ := hb
      rcases lt_or_eq_of_le hj with hjm | rfl
      · left
        refine ⟨⟨⟨(j + 1, matrix_path Z (Real.log ‖inv_product_pos_and_le_inv_mul_pow (j + 1)‖) b), hjm, (representative_mem_and_dist_le _ h_le_6652).1,
          ball_centers_eq_of_dist_le Z _ (representative_mem_and_dist_le _ h_le_6652).2⟩, none⟩, Or.inl ⟨⟨rfl, z, rfl, ?_⟩, rfl⟩⟩
        have h2 := exists_adic_ultraproduct_field (z.1 - b) (b - matrix_path Z (Real.log ‖inv_product_pos_and_le_inv_mul_pow (j + 1)‖) b)
        rw [sub_add_sub_cancel] at h2
        have h3 : ‖z.1 - b‖ < ‖inv_product_pos_and_le_inv_mul_pow j‖ := by
          rw [← norm_neg, neg_sub]
          exact lt_of_lt_of_eq hbz (hr j hj)
        have h4 : ‖b - matrix_path Z (Real.log ‖inv_product_pos_and_le_inv_mul_pow (j + 1)‖) b‖ < ‖inv_product_pos_and_le_inv_mul_pow j‖ := by
          rw [← norm_neg, neg_sub]
          have := (representative_mem_and_dist_le (Real.log ‖inv_product_pos_and_le_inv_mul_pow (j + 1)‖) h_le_6652).2
          rw [hr (j + 1) hjm] at this
          exact lt_of_le_of_lt this (hG.2.2.1 j hjm)
        exact lt_of_le_of_lt h2 (max_lt h3 h4)
      · right; right
        refine ⟨0, le_rfl, ?_⟩
        refine (star_directional_order_estimate p l hl Z a (inv_product_pos_and_le_inv_mul_pow j) _).2 (some z) (by simp) ?_
        intro g hg σ hσ
        have hc : extend_on_option Z a (Real.log ‖inv_product_pos_and_le_inv_mul_pow j‖) (some z) ∈ Z := by
          show finite_matrix_transform Z _ z.1 ∈ Z
          unfold finite_matrix_transform
          rw [ite_cond_eq_true _ _ (eq_true ⟨b, h_le_6652, hbz⟩)]
          exact (Classical.epsilon_spec
            (p := fun y => y ∈ Z ∧ ‖y - z.1‖ < Real.exp (Real.log ‖inv_product_pos_and_le_inv_mul_pow j‖)) ⟨b, h_le_6652, hbz⟩).1
        exact (hG.2.2.2.2 _ hc g hg σ hσ).1
    · right; left
      push Not at hb
      exact closed_ball_center_condition p l hl Z base hB a (inv_product_pos_and_le_inv_mul_pow j) z hb

theorem mk_ne_zero_4 (x : ℝ) (k : ℤ) : mk x k ≠ 0 := WithZero.coe_ne_zero

theorem log_value_mk (x : ℝ) (k : ℤ) : eta_100 (mk x k) = x := by
  simp [eta_100, mk]

theorem order_mk_3 (x : ℝ) (k : ℤ) : sum_109 (mk x k) = -k := by
  simp [sum_109, mk]

theorem mk_le_iff_lex (x x' : ℝ) (k k' : ℤ) :
    mk x k ≤ mk x' k' ↔ x < x' ∨ (x = x' ∧ k ≤ k') := by
  unfold mk
  rw [WithZero.coe_le_coe, Multiplicative.ofAdd_le, Prod.Lex.toLex_le_toLex]

theorem value_one_eq_mk : (1 : Γ) = mk 0 0 := rfl

theorem mk_div_mk_1 (x x' : ℝ) (k k' : ℤ) : mk x k / mk x' k' = mk (x - x') (k - k') := by
  unfold mk
  rw [← WithZero.coe_div]
  rfl

theorem valuation_polynomial_embedding {p : ℕ} [Fact p.Prime] (a : matrices_over_subring p) (t : Bool) (s : ℝ) (k : ℤ)
    (P : (matrices_over_subring p)[X]) : aeval_preserves_congruence a t s k (algebraMap (matrices_over_subring p)[X] (assemble_coefficient_data p) P) = exists_uniform_exponent_for_matrix_coefficients a t s k P :=
  Classical.choose_spec (coefficient_specialization_eq p a t s k) P

theorem valuation_eq_num_div_denom {p : ℕ} [Fact p.Prime] (a : matrices_over_subring p) (t : Bool) (s : ℝ) (k : ℤ)
    (g : assemble_coefficient_data p) : aeval_preserves_congruence a t s k g = exists_uniform_exponent_for_matrix_coefficients a t s k g.num / exists_uniform_exponent_for_matrix_coefficients a t s k g.denom := by
  conv_lhs => rw [← RatFunc.num_div_denom g]
  rw [map_div₀, valuation_polynomial_embedding, valuation_polynomial_embedding]

theorem exists_affine_zero_between (A B lo hi : ℝ) (hle : lo ≤ hi) (h1 : A + B * lo < 0)
    (h2 : 0 < A + B * hi) : ∃ σ, lo < σ ∧ σ < hi ∧ A + B * σ = 0 := by
  have hc : ContinuousOn (fun σ : ℝ => A + B * σ) (Set.Icc lo hi) := by fun_prop
  obtain ⟨σ, ⟨hs1, det_eq_weight_two_minor⟩, hs⟩ := intermediate_value_Ioo hle hc ⟨h1, h2⟩
  exact ⟨σ, hs1, det_eq_weight_two_minor, hs⟩

theorem translated_polynomial_ne_zero {p : ℕ} [Fact p.Prime] (b : matrices_over_subring p) (P : (matrices_over_subring p)[X]) (hP : P ≠ 0) :
    ex b P ≠ 0 := by
  intro h
  apply hP
  have : (ex b P).comp (X - C b) = P := by
    simp [ex, Polynomial.comp_assoc]
  rw [← this, h, Polynomial.zero_comp]

theorem affine_terms_distinct_between_breakpoints {p : ℕ} [Fact p.Prime] (b : matrices_over_subring p) (P : (matrices_over_subring p)[X]) (hP : P ≠ 0)
    (lo hi : ℝ) (hlt : lo < hi)
    (hc : ∀ i ∈ (ex b P).support, ∀ j ∈ (ex b P).support, i ≠ j → ∀ σ, lo < σ → σ < hi →
      Real.log ‖(ex b P).coeff i‖ + i * σ ≠ Real.log ‖(ex b P).coeff j‖ + j * σ) :
    ∃ n ∈ (ex b P).support,
      exists_uniform_exponent_for_matrix_coefficients b true hi (-1) P = mk (Real.log ‖(ex b P).coeff n‖ + n * hi) (-1 * n) ∧
      exists_uniform_exponent_for_matrix_coefficients b true lo 1 P = mk (Real.log ‖(ex b P).coeff n‖ + n * lo) (1 * n) := by
  have eva_108 : (ex b P).support.Nonempty :=
    Polynomial.support_nonempty.2 (translated_polynomial_ne_zero b P hP)
  set L : ℕ → ℝ := fun i => Real.log ‖(ex b P).coeff i‖ with hL
  set mid := (lo + hi) / 2 with hmid
  have hm1 : lo < mid := by rw [hmid]; linarith
  have par_101 : mid < hi := by rw [hmid]; linarith
  obtain ⟨n, hn, hmax⟩ := Finset.exists_max_image _ (fun i : ℕ => L i + i * mid) eva_108
  have hstrict : ∀ i ∈ (ex b P).support, i ≠ n → L i + i * mid < L n + n * mid := fun i hi combine_arithmetic_bounds =>
    lt_of_le_of_ne (hmax i hi) (hc i hi n hn combine_arithmetic_bounds mid hm1 par_101)
  have h_ne_161 : ∀ i ∈ (ex b P).support, i ≠ n →
      L i + i * hi < L n + n * hi ∨ (L i + i * hi = L n + n * hi ∧ n < i) := by
    intro i hi' combine_arithmetic_bounds
    have hs := hstrict i hi' combine_arithmetic_bounds
    rcases lt_trichotomy (L i + i * hi) (L n + n * hi) with h | h | h
    · exact Or.inl h
    · refine Or.inr ⟨h, ?_⟩
      have h1 : ((n : ℝ) - i) * (mid - hi) > 0 := by nlinarith
      have h2 : (n : ℝ) - i < 0 := by
        by_contra hh
        nlinarith [not_lt.mp hh]
      exact_mod_cast (show (n : ℝ) < i by linarith)
    · exfalso
      obtain ⟨σ, hs1, det_eq_weight_two_minor, h_le_7763⟩ := exists_affine_zero_between (L i - L n) ((i : ℝ) - n) mid hi par_101.le
        (by linarith) (by linarith)
      exact hc i hi' n hn combine_arithmetic_bounds σ (by linarith) det_eq_weight_two_minor (by linarith)
  have h_ne_84 : ∀ i ∈ (ex b P).support, i ≠ n →
      L i + i * lo < L n + n * lo ∨ (L i + i * lo = L n + n * lo ∧ i < n) := by
    intro i hi' combine_arithmetic_bounds
    have hs := hstrict i hi' combine_arithmetic_bounds
    rcases lt_trichotomy (L i + i * lo) (L n + n * lo) with h | h | h
    · exact Or.inl h
    · refine Or.inr ⟨h, ?_⟩
      have h1 : ((n : ℝ) - i) * (mid - lo) > 0 := by nlinarith
      have h2 : (n : ℝ) - i > 0 := by
        by_contra hh
        nlinarith [not_lt.mp hh]
      exact_mod_cast (show (i : ℝ) < n by linarith)
    · exfalso
      obtain ⟨σ, hs1, det_eq_weight_two_minor, h_le_7763⟩ := exists_affine_zero_between (L n - L i) ((n : ℝ) - i) lo mid hm1.le
        (by linarith) (by linarith)
      exact hc i hi' n hn combine_arithmetic_bounds σ hs1 (by linarith) (by linarith)
  refine ⟨n, hn, ?_, ?_⟩
  · unfold exists_uniform_exponent_for_matrix_coefficients
    simp only [↓reduceIte]
    apply le_antisymm
    · refine Finset.sup_le fun i hi' => ?_
      by_cases combine_arithmetic_bounds : i = n
      · rw [combine_arithmetic_bounds]
      · rw [mk_le_iff_lex]
        rcases h_ne_161 i hi' combine_arithmetic_bounds with h | ⟨h1, h2⟩
        · exact Or.inl h
        · exact Or.inr ⟨h1, by omega⟩
    · exact Finset.le_sup (f := fun i : ℕ =>
        mk ((if true = true then Real.log ‖(ex b P).coeff i‖ else 0) + (i : ℝ) * hi) (-1 * (i : ℤ)))
        hn
  · unfold exists_uniform_exponent_for_matrix_coefficients
    simp only [↓reduceIte]
    apply le_antisymm
    · refine Finset.sup_le fun i hi' => ?_
      by_cases combine_arithmetic_bounds : i = n
      · rw [combine_arithmetic_bounds]
      · rw [mk_le_iff_lex]
        rcases h_ne_84 i hi' combine_arithmetic_bounds with h | ⟨h1, h2⟩
        · exact Or.inl h
        · exact Or.inr ⟨h1, by omega⟩
    · exact Finset.le_sup (f := fun i : ℕ =>
        mk ((if true = true then Real.log ‖(ex b P).coeff i‖ else 0) + (i : ℝ) * lo) (1 * (i : ℤ)))
        hn

theorem coefficient_lines_intersection {p : ℕ} [Fact p.Prime] (b : matrices_over_subring p) (g : assemble_coefficient_data p) (P Q : (matrices_over_subring p)[X])
    (hP : P = g.num ∨ P = g.denom) (hQ : Q = g.num ∨ Q = g.denom) (i j : ℕ) (hij : i ≠ j)
    (hi : i ∈ (ex b P).support) (hj : j ∈ (ex b Q).support) (σ : ℝ)
    (h : Real.log ‖(ex b P).coeff i‖ + i * σ = Real.log ‖(ex b Q).coeff j‖ + j * σ) :
    σ ∈ trace_minimizer_condition b g :=
  ⟨P, by rcases hP with rfl | rfl <;> simp, Q, by rcases hQ with rfl | rfl <;> simp, i, j, hij,
    Polynomial.mem_support_iff.1 hi, Polynomial.mem_support_iff.1 hj, h⟩

theorem log_value_between_breakpoints {p : ℕ} [Fact p.Prime] (b : matrices_over_subring p) (lo hi : ℝ) (hlt : lo < hi)
    (g : assemble_coefficient_data p) (hc : ∀ σ ∈ trace_minimizer_condition b g, ¬ (lo < σ ∧ σ < hi)) :
    sum_109 (aeval_preserves_congruence b true lo 1 g) = -sum_109 (aeval_preserves_congruence b true hi (-1) g) ∧
    eta_100 (aeval_preserves_congruence b true lo 1 g) = eta_100 (aeval_preserves_congruence b true hi (-1) g) - (hi - lo) * sum_109 (aeval_preserves_congruence b true hi (-1) g) ∧
    (aeval_preserves_congruence b true hi (-1) g ≤ 1 ↔ aeval_preserves_congruence b true lo 1 g ≤ 1) := by
  by_cases hg : g = 0
  · subst hg
    simp [sum_109, eta_100]
  have hnum := RatFunc.num_ne_zero hg
  have hden := RatFunc.denom_ne_zero g
  have own : ∀ P : (matrices_over_subring p)[X], (P = g.num ∨ P = g.denom) →
      ∀ i ∈ (ex b P).support, ∀ j ∈ (ex b P).support, i ≠ j → ∀ σ, lo < σ → σ < hi →
        Real.log ‖(ex b P).coeff i‖ + i * σ ≠ Real.log ‖(ex b P).coeff j‖ + j * σ :=
    fun P hP i hi j hj hij σ h1 h2 h =>
      hc σ (coefficient_lines_intersection b g P P hP hP i j hij hi hj σ h) ⟨h1, h2⟩
  obtain ⟨n1, hn1, h_loc_11006, h_arg_11100⟩ := affine_terms_distinct_between_breakpoints b g.num hnum lo hi hlt (own _ (Or.inl rfl))
  obtain ⟨power_growth_estimate_of_le_pow, hn2, h_arg_10063, h_le_4610⟩ := affine_terms_distinct_between_breakpoints b g.denom hden lo hi hlt (own _ (Or.inr rfl))
  have cross : n1 ≠ power_growth_estimate_of_le_pow → ∀ σ, lo < σ → σ < hi →
      Real.log ‖(ex b g.num).coeff n1‖ + n1 * σ ≠ Real.log ‖(ex b g.denom).coeff power_growth_estimate_of_le_pow‖ + power_growth_estimate_of_le_pow * σ :=
    fun eva_108 σ h1 h2 h =>
      hc σ (coefficient_lines_intersection b g _ _ (Or.inl rfl) (Or.inr rfl) n1 power_growth_estimate_of_le_pow eva_108 hn1 hn2 σ h) ⟨h1, h2⟩
  set A1 := Real.log ‖(ex b g.num).coeff n1‖
  set A2 := Real.log ‖(ex b g.denom).coeff power_growth_estimate_of_le_pow‖
  rw [valuation_eq_num_div_denom, valuation_eq_num_div_denom, h_loc_11006, h_arg_11100, h_arg_10063, h_le_4610, mk_div_mk_1,
    mk_div_mk_1, order_mk_3, order_mk_3, log_value_mk, log_value_mk,
    value_one_eq_mk, mk_le_iff_lex, mk_le_iff_lex]
  refine ⟨by ring, by push_cast; ring, ?_⟩
  by_cases hn : n1 = power_growth_estimate_of_le_pow
  · subst hn
    constructor
    · rintro (h | ⟨h, _⟩)
      · left; linarith
      · right; constructor <;> linarith
    · rintro (h | ⟨h, _⟩)
      · left; linarith
      · right; constructor <;> linarith
  · have cr := cross hn
    have hlen : 0 < hi - lo := by linarith
    rcases lt_or_gt_of_ne hn with h12 | h12
    · have hB : (n1 : ℝ) < power_growth_estimate_of_le_pow := by exact_mod_cast h12
      have hd : A1 + n1 * lo - (A2 +      power_growth_estimate_of_le_pow * lo) - (A1 + n1 * hi - (A2 + power_growth_estimate_of_le_pow * hi)) =
          (hi - lo) * (power_growth_estimate_of_le_pow - n1) := by ring
      have hpos : 0 < (hi - lo) * ((power_growth_estimate_of_le_pow : ℝ) - n1) := mul_pos hlen (by linarith)
      constructor
      · rintro (h | ⟨_, h'⟩)
        · by_cases hl : A1 + n1 * lo      - (A2 + power_growth_estimate_of_le_pow * lo) ≤ 0
          · rcases hl.lt_or_eq with hl    | hl
            · exact Or.inl hl
            · exact Or.inr ⟨hl, by omega⟩
          · exfalso
            push Not at hl
            obtain ⟨σ, s1, s2, mul_vec_eq_zero_of_det_ne_zero⟩ := exists_affine_zero_between (A2 - A1) ((power_growth_estimate_of_le_pow : ℝ) - n1) lo hi hlt.le
              (by linarith) (by linarith)
            exact cr σ s1 s2 (by linarith)
        · exfalso; omega
      · rintro (h | ⟨h, _⟩)
        · exact Or.inl (by linarith)
        · exact Or.inl (by linarith)
    · have hB : (power_growth_estimate_of_le_pow : ℝ) < n1 := by exact_mod_cast h12
      have hd : A1 + n1 * hi - (A2 +      power_growth_estimate_of_le_pow * hi) - (A1 + n1 * lo - (A2 + power_growth_estimate_of_le_pow * lo)) =
          (hi - lo) * (n1 - power_growth_estimate_of_le_pow) := by ring
      have hpos : 0 < (hi - lo) * ((n1    : ℝ) - power_growth_estimate_of_le_pow) := mul_pos hlen (by linarith)
      constructor
      · rintro (h | ⟨h, _⟩)
        · exact Or.inl (by linarith)
        · exact Or.inl (by linarith)
      · rintro (h | ⟨_, h'⟩)
        · by_cases hh : A1 + n1 * hi      - (A2 + power_growth_estimate_of_le_pow * hi) ≤ 0
          · rcases hh.lt_or_eq with hh    | hh
            · exact Or.inl hh
            · exact Or.inr ⟨hh, by omega⟩
          · exfalso
            push Not at hh
            obtain ⟨σ, s1, s2, mul_vec_eq_zero_of_det_ne_zero⟩ := exists_affine_zero_between (A1 - A2) ((n1 : ℝ) - power_growth_estimate_of_le_pow) lo hi hlt.le
              (by linarith) (by linarith)
            exact cr σ s1 s2 (by linarith)
        · exfalso; omega

theorem radius_norm_antitone {p : ℕ} [Fact p.Prime] (m : ℕ) (inv_product_pos_and_le_inv_mul_pow : ℕ → matrices_over_subring p)
    (h : ∀ j < m, ‖inv_product_pos_and_le_inv_mul_pow (j + 1)‖ < ‖inv_product_pos_and_le_inv_mul_pow j‖) (i i' : ℕ) (hii : i ≤ i') (hi' : i' ≤ m) :
    ‖inv_product_pos_and_le_inv_mul_pow i'‖ ≤ ‖inv_product_pos_and_le_inv_mul_pow i‖ := by
  induction i', hii using Nat.le_induction with
  | base => exact le_rfl
  | succ k hk ih => exact (h k (by omega)).le.trans (ih (by omega))

theorem cover_center_comparison {p : ℕ} [Fact p.Prime] (T : matrices_over_subring p → Set (assemble_coefficient_data p)) (Z : Finset (matrices_over_subring p))
    (m : ℕ) (inv_product_pos_and_le_inv_mul_pow : ℕ → matrices_over_subring p) (hG : Num_100 p Z T m inv_product_pos_and_le_inv_mul_pow) (j : ℕ) (y : linear_projection_condition Z m inv_product_pos_and_le_inv_mul_pow)
    (hy : y.1.1 = j + 1) (z : matrices_over_subring p) (hz : ‖z - y.1.2‖ < ‖inv_product_pos_and_le_inv_mul_pow j‖) :
    finite_matrix_transform Z (Real.log ‖inv_product_pos_and_le_inv_mul_pow j‖) z = y.1.2 := by
  have hjm : j < m := by have := y.2.1; omega
  have hr : ∀ i ≤ m, Real.exp (Real.log ‖inv_product_pos_and_le_inv_mul_pow i‖) = ‖inv_product_pos_and_le_inv_mul_pow i‖ := fun i hi =>
    Real.exp_log (norm_pos_iff.2 (hG.2.1 i hi))
  have h_loc_17408 : y.1.2 ∈ Z := y.2.2.1
  have hlt : ‖inv_product_pos_and_le_inv_mul_pow (j + 1)‖ < ‖inv_product_pos_and_le_inv_mul_pow j‖ := hG.2.2.1 j hjm
  unfold finite_matrix_transform
  have hex : ∃ w ∈ Z, ‖w - z‖ < Real.exp (Real.log ‖inv_product_pos_and_le_inv_mul_pow j‖) :=
    ⟨y.1.2, h_loc_17408, by rw [hr j hjm.le, ← norm_neg, neg_sub]; exact hz⟩
  simp only [hex, ↓reduceIte]
  calc _ = matrix_path Z (Real.log ‖inv_product_pos_and_le_inv_mul_pow y.1.1‖) y.1.2 := ?_
    _ = y.1.2 := y.2.2.2
  unfold matrix_path
  congr 1
  funext w
  apply propext
  rw [hr j hjm.le, hr _ y.2.1, hy]
  constructor
  · rintro ⟨hw, h1⟩
    refine ⟨hw, ?_⟩
    by_cases hwy : w = y.1.2
    · rw [hwy, sub_self, norm_zero]; exact norm_nonneg _
    obtain ⟨-, -, i, has_fderiv_at_im_of_has_deriv_at, hi⟩ := hG.2.2.2.1 w hw y.1.2 h_loc_17408 hwy
    have h2 : ‖w - y.1.2‖ < ‖inv_product_pos_and_le_inv_mul_pow j‖ := by
      have := exists_adic_ultraproduct_field (w - z) (z - y.1.2)
      rw [sub_add_sub_cancel] at this
      exact this.trans_lt (max_lt h1 hz)
    rw [← hi] at h2 ⊢
    have hji : j < i := by
      by_contra hh
      exact absurd (radius_norm_antitone m inv_product_pos_and_le_inv_mul_pow hG.2.2.1 i j (by omega) hjm.le) (not_le.2 h2)
    exact radius_norm_antitone m inv_product_pos_and_le_inv_mul_pow hG.2.2.1 (j + 1) i (by omega) has_fderiv_at_im_of_has_deriv_at
  · rintro ⟨hw, h1⟩
    refine ⟨hw, ?_⟩
    have := exists_adic_ultraproduct_field (w - y.1.2) (y.1.2 - z)
    rw [sub_add_sub_cancel] at this
    refine this.trans_lt (max_lt (h1.trans_lt hlt) ?_)
    rw [← norm_neg, neg_sub]
    exact hz

theorem prime_power_window_valuation (p : ℕ) [Fact p.Prime] (l : matrices_over_subring p → matrices_over_subring p) (hl : is_continuous_matrix_operator p l)
    (valuation_monomial_lt_comparison : (assemble_coefficient_data p → assemble_coefficient_data p) → Set (assemble_coefficient_data p)) (Z : Finset (matrices_over_subring p)) (m : ℕ) (inv_product_pos_and_le_inv_mul_pow : ℕ → matrices_over_subring p)
    (hG : Num_100 p Z (fun b => valuation_monomial_lt_comparison (det_linear_evaluations_eq_det_mul_det l b)) m inv_product_pos_and_le_inv_mul_pow) (e e' : Σ x : linear_projection_condition Z m inv_product_pos_and_le_inv_mul_pow, (matrix_directional_valuation_data p l hl Z m inv_product_pos_and_le_inv_mul_pow x).Dir)
    (h : directional_continuity_condition p l hl Z m inv_product_pos_and_le_inv_mul_pow e e') :
    (matrix_directional_valuation_data p l hl Z m inv_product_pos_and_le_inv_mul_pow e.1).δ e.2 = (matrix_directional_valuation_data p l hl Z m inv_product_pos_and_le_inv_mul_pow e'.1).δ e'.2 ∧ ∃ len : ℝ, 0 < len ∧
      ∀ g ∈ valuation_monomial_lt_comparison ((matrix_directional_valuation_data p l hl Z m inv_product_pos_and_le_inv_mul_pow e.1).δ e.2),
        sum_109 ((matrix_directional_valuation_data p l hl Z m inv_product_pos_and_le_inv_mul_pow e'.1).w e'.2 g) = -sum_109 ((matrix_directional_valuation_data p l hl Z m inv_product_pos_and_le_inv_mul_pow e.1).w e.2 g) ∧
        eta_100 ((matrix_directional_valuation_data p l hl Z m inv_product_pos_and_le_inv_mul_pow e'.1).w e'.2 g) =
          eta_100 ((matrix_directional_valuation_data p l hl Z m inv_product_pos_and_le_inv_mul_pow e.1).w e.2 g) - len * sum_109 ((matrix_directional_valuation_data p l hl Z m inv_product_pos_and_le_inv_mul_pow e.1).w e.2 g) ∧
        ((matrix_directional_valuation_data p l hl Z m inv_product_pos_and_le_inv_mul_pow e.1).w e.2 g ≤ 1 ↔ (matrix_directional_valuation_data p l hl Z m inv_product_pos_and_le_inv_mul_pow e'.1).w e'.2 g ≤ 1) := by
  rcases h with ⟨hd, lie_bracket_eq_zero_of_ne⟩ | ⟨hd, he⟩
  · obtain ⟨x, d⟩ := e
    obtain ⟨y, d'⟩ := e'
    dsimp only at hd lie_bracket_eq_zero_of_ne
    subst lie_bracket_eq_zero_of_ne
    obtain ⟨h_loc_9611, z, rfl, hz⟩ := hd
    have hc := cover_center_comparison _ Z m inv_product_pos_and_le_inv_mul_pow hG x.1.1 y h_loc_9611 z.1 hz
    have hjm : x.1.1 < m := by have := y.2.1; omega
    have h_loc_17408 : y.1.2 ∈ Z := y.2.2.1
    have hlt : Real.log ‖inv_product_pos_and_le_inv_mul_pow (x.1.1 + 1)‖ < Real.log ‖inv_product_pos_and_le_inv_mul_pow x.1.1‖ :=
      Real.log_lt_log (norm_pos_iff.2 (hG.2.1 _ (by omega))) (hG.2.2.1 _ hjm)
    refine ⟨?_, Real.log ‖inv_product_pos_and_le_inv_mul_pow x.1.1‖ - Real.log ‖inv_product_pos_and_le_inv_mul_pow y.1.1‖, by rw [h_loc_9611]; linarith,
      fun g hg => ?_⟩
    · show det_linear_evaluations_eq_det_mul_det l (finite_matrix_transform Z (Real.log ‖inv_product_pos_and_le_inv_mul_pow x.1.1‖) z.1) = det_linear_evaluations_eq_det_mul_det l y.1.2
      rw [hc]
    · change g ∈ valuation_monomial_lt_comparison (det_linear_evaluations_eq_det_mul_det l (finite_matrix_transform Z (Real.log ‖inv_product_pos_and_le_inv_mul_pow x.1.1‖) z.1)) at hg
      rw [hc] at hg
      have h_loc_16502 : ∀ σ ∈ trace_minimizer_condition y.1.2 g,
          ¬ (Real.log ‖inv_product_pos_and_le_inv_mul_pow (x.1.1 + 1)‖ < σ ∧ σ < Real.log ‖inv_product_pos_and_le_inv_mul_pow x.1.1‖) :=
        fun σ hσ => (hG.2.2.2.2 _ h_loc_17408 g hg σ hσ).2.2 _ hjm
      obtain ⟨c1, c2, curve_point_vanishing_of_fiber_hypotheses⟩ := log_value_between_breakpoints y.1.2 _ _ hlt g h_loc_16502
      rw [← h_loc_9611] at c1 c2 curve_point_vanishing_of_fiber_hypotheses
      have hw1 : (matrix_directional_valuation_data p l hl Z m inv_product_pos_and_le_inv_mul_pow x).w (some z) g =
          aeval_preserves_congruence y.1.2 true (Real.log ‖inv_product_pos_and_le_inv_mul_pow x.1.1‖) (-1) g := by
        show aeval_preserves_congruence (finite_matrix_transform Z (Real.log ‖inv_product_pos_and_le_inv_mul_pow x.1.1‖) z.1) true (Real.log ‖inv_product_pos_and_le_inv_mul_pow x.1.1‖) (-1) g = _
        rw [hc]
      have exists_norm_reduction : (matrix_directional_valuation_data p l hl Z m inv_product_pos_and_le_inv_mul_pow y).w none g = aeval_preserves_congruence y.1.2 true (Real.log ‖inv_product_pos_and_le_inv_mul_pow y.1.1‖) 1 g :=
        rfl
      dsimp only
      rw [hw1, exists_norm_reduction]
      exact ⟨c1, c2, curve_point_vanishing_of_fiber_hypotheses⟩
  · obtain ⟨y, d'⟩ := e
    obtain ⟨x, d⟩ := e'
    dsimp only at hd he
    subst he
    obtain ⟨h_loc_9611, z, rfl, hz⟩ := hd
    have hc := cover_center_comparison _ Z m inv_product_pos_and_le_inv_mul_pow hG x.1.1 y h_loc_9611 z.1 hz
    have hjm : x.1.1 < m := by have := y.2.1; omega
    have h_loc_17408 : y.1.2 ∈ Z := y.2.2.1
    have hlt : Real.log ‖inv_product_pos_and_le_inv_mul_pow (x.1.1 + 1)‖ < Real.log ‖inv_product_pos_and_le_inv_mul_pow x.1.1‖ :=
      Real.log_lt_log (norm_pos_iff.2 (hG.2.1 _ (by omega))) (hG.2.2.1 _ hjm)
    refine ⟨?_, Real.log ‖inv_product_pos_and_le_inv_mul_pow x.1.1‖ - Real.log ‖inv_product_pos_and_le_inv_mul_pow y.1.1‖, by rw [h_loc_9611]; linarith,
      fun g hg => ?_⟩
    · show det_linear_evaluations_eq_det_mul_det l y.1.2 = det_linear_evaluations_eq_det_mul_det l (finite_matrix_transform Z (Real.log ‖inv_product_pos_and_le_inv_mul_pow x.1.1‖) z.1)
      rw [hc]
    · change g ∈ valuation_monomial_lt_comparison (det_linear_evaluations_eq_det_mul_det l y.1.2) at hg
      have h_loc_16502 : ∀ σ ∈ trace_minimizer_condition y.1.2 g,
          ¬ (Real.log ‖inv_product_pos_and_le_inv_mul_pow (x.1.1 + 1)‖ < σ ∧ σ < Real.log ‖inv_product_pos_and_le_inv_mul_pow x.1.1‖) :=
        fun σ hσ => (hG.2.2.2.2 _ h_loc_17408 g hg σ hσ).2.2 _ hjm
      obtain ⟨c1, c2, curve_point_vanishing_of_fiber_hypotheses⟩ := log_value_between_breakpoints y.1.2 _ _ hlt g h_loc_16502
      rw [← h_loc_9611] at c1 c2 curve_point_vanishing_of_fiber_hypotheses
      have hw1 : (matrix_directional_valuation_data p l hl Z m inv_product_pos_and_le_inv_mul_pow x).w (some z) g =
          aeval_preserves_congruence y.1.2 true (Real.log ‖inv_product_pos_and_le_inv_mul_pow x.1.1‖) (-1) g := by
        show aeval_preserves_congruence (finite_matrix_transform Z (Real.log ‖inv_product_pos_and_le_inv_mul_pow x.1.1‖) z.1) true (Real.log ‖inv_product_pos_and_le_inv_mul_pow x.1.1‖) (-1) g = _
        rw [hc]
      have exists_norm_reduction : (matrix_directional_valuation_data p l hl Z m inv_product_pos_and_le_inv_mul_pow y).w none g = aeval_preserves_congruence y.1.2 true (Real.log ‖inv_product_pos_and_le_inv_mul_pow y.1.1‖) 1 g :=
        rfl
      dsimp only
      rw [hw1, exists_norm_reduction]
      refine ⟨by omega, ?_, curve_point_vanishing_of_fiber_hypotheses.symm⟩
      rw [c2, c1]
      push_cast
      ring


theorem representative_dist_lt_radius {p : ℕ} [Fact p.Prime] (s : ℝ) (x : matrices_over_subring p) :
    ‖binary_form_eq_sum_monomials s x - x‖ < Real.exp s :=
  Classical.epsilon_spec (p := fun y => ‖y - x‖ < Real.exp s)
    ⟨x, by simpa using Real.exp_pos s⟩

theorem representative_eq_of_dist_lt {p : ℕ} [Fact p.Prime] (s : ℝ) {x x' : matrices_over_subring p}
    (h : ‖x - x'‖ < Real.exp s) : binary_form_eq_sum_monomials s x = binary_form_eq_sum_monomials s x' := by
  unfold binary_form_eq_sum_monomials
  congr 1
  funext y
  apply propext
  constructor
  · intro h1
    have := exists_adic_ultraproduct_field (y - x) (x - x')
    rw [sub_add_sub_cancel] at this
    exact this.trans_lt (max_lt h1 h)
  · intro h1
    have := exists_adic_ultraproduct_field (y - x') (x' - x)
    rw [sub_add_sub_cancel, ← norm_neg (x' - x), neg_sub] at this
    exact this.trans_lt (max_lt h1 h)

theorem cover_radius_eq_norm {p : ℕ} [Fact p.Prime] {Z : Finset (matrices_over_subring p)} {T : matrices_over_subring p → Set (assemble_coefficient_data p)}
    {m : ℕ} {inv_product_pos_and_le_inv_mul_pow : ℕ → matrices_over_subring p} (hG : Num_100 p Z T m inv_product_pos_and_le_inv_mul_pow) {j : ℕ} (hj : j ≤ m) :
    Real.exp (Real.log ‖inv_product_pos_and_le_inv_mul_pow j‖) = ‖inv_product_pos_and_le_inv_mul_pow j‖ :=
  Real.exp_log (norm_pos_iff.mpr (hG.2.1 j hj))

theorem level_zero_eq_root {p : ℕ} [Fact p.Prime] {Z : Finset (matrices_over_subring p)} {T : matrices_over_subring p → Set (assemble_coefficient_data p)}
    {m : ℕ} {inv_product_pos_and_le_inv_mul_pow : ℕ → matrices_over_subring p} (hG : Num_100 p Z T m inv_product_pos_and_le_inv_mul_pow) (x : linear_projection_condition Z m inv_product_pos_and_le_inv_mul_pow) (hx : x.1.1 = 0) :
    x = finite_cover_of_zero_mem Z m inv_product_pos_and_le_inv_mul_pow hG.1 := by
  obtain ⟨⟨j, a⟩, hjm, ha, hc⟩ := x
  simp only at hx
  subst hx
  have hc' : matrix_path Z (Real.log ‖inv_product_pos_and_le_inv_mul_pow 0‖) a = a := hc
  have hd : ‖a - 0‖ ≤ Real.exp (Real.log ‖inv_product_pos_and_le_inv_mul_pow 0‖) := by
    rw [cover_radius_eq_norm hG (Nat.zero_le m)]
    by_cases h0 : a = 0
    · simp [h0]
    · exact (hG.2.2.2.1 a ha 0 hG.1 h0).2.1.le
  apply Subtype.ext
  show ((0 : ℕ), a) = (0, matrix_path Z (Real.log ‖inv_product_pos_and_le_inv_mul_pow 0‖) 0)
  rw [Prod.mk.injEq]
  exact ⟨rfl, hc'.symm.trans (ball_centers_eq_of_dist_le Z _ hd)⟩

theorem exists_parent_vertex {p : ℕ} [Fact p.Prime] {Z : Finset (matrices_over_subring p)} {T : matrices_over_subring p → Set (assemble_coefficient_data p)}
    {m : ℕ} {inv_product_pos_and_le_inv_mul_pow : ℕ → matrices_over_subring p} (hG : Num_100 p Z T m inv_product_pos_and_le_inv_mul_pow) (x : linear_projection_condition Z m inv_product_pos_and_le_inv_mul_pow) (i : ℕ)
    (hi : x.1.1 = i + 1) :
    ∃ (y : linear_projection_condition Z m inv_product_pos_and_le_inv_mul_pow) (d : padic_neighborhood y.1.2 (Real.log ‖inv_product_pos_and_le_inv_mul_pow y.1.1‖)),
      d ≠ none ∧ projection_point_condition y d x := by
  have has_fderiv_at_im_of_has_deriv_at : i ≤ m := by have := x.2.1; omega
  have hcs := representative_mem_and_dist_le (Real.log ‖inv_product_pos_and_le_inv_mul_pow i‖) x.2.2.1
  have hr := representative_dist_lt_radius (Real.log ‖inv_product_pos_and_le_inv_mul_pow i‖) x.1.2
  have h_loc_5812 := representative_eq_of_dist_lt (Real.log ‖inv_product_pos_and_le_inv_mul_pow i‖) hr
  have hz : ‖binary_form_eq_sum_monomials (Real.log ‖inv_product_pos_and_le_inv_mul_pow i‖) x.1.2 - matrix_path Z (Real.log ‖inv_product_pos_and_le_inv_mul_pow i‖) x.1.2‖ ≤
      Real.exp (Real.log ‖inv_product_pos_and_le_inv_mul_pow i‖) := by
    have := exists_adic_ultraproduct_field (binary_form_eq_sum_monomials (Real.log ‖inv_product_pos_and_le_inv_mul_pow i‖) x.1.2 - x.1.2)
      (x.1.2 - matrix_path Z (Real.log ‖inv_product_pos_and_le_inv_mul_pow i‖) x.1.2)
    rw [sub_add_sub_cancel] at this
    refine this.trans (max_le hr.le ?_)
    rw [← norm_neg, neg_sub]
    exact hcs.2
  refine ⟨⟨(i, matrix_path Z (Real.log ‖inv_product_pos_and_le_inv_mul_pow i‖) x.1.2), has_fderiv_at_im_of_has_deriv_at, hcs.1, ball_centers_eq_of_dist_le Z _ hcs.2⟩,
    some ⟨binary_form_eq_sum_monomials (Real.log ‖inv_product_pos_and_le_inv_mul_pow i‖) x.1.2, hz, h_loc_5812⟩, Option.some_ne_none _, hi, _, rfl, ?_⟩
  show ‖binary_form_eq_sum_monomials (Real.log ‖inv_product_pos_and_le_inv_mul_pow i‖) x.1.2 - x.1.2‖ < ‖inv_product_pos_and_le_inv_mul_pow i‖
  exact hr.trans_eq (cover_radius_eq_norm hG has_fderiv_at_im_of_has_deriv_at)

theorem valuation_cover_connectivity (p : ℕ) [Fact p.Prime] (l : matrices_over_subring p → matrices_over_subring p) (hl : is_continuous_matrix_operator p l) (Z : Finset (matrices_over_subring p))
    (T : matrices_over_subring p → Set (assemble_coefficient_data p)) (m : ℕ) (inv_product_pos_and_le_inv_mul_pow : ℕ → matrices_over_subring p) (hG : Num_100 p Z T m inv_product_pos_and_le_inv_mul_pow) :
    (∀ x, Relation.ReflTransGen (fun y z => ∃ d d', directional_continuity_condition p l hl Z m inv_product_pos_and_le_inv_mul_pow ⟨y, d⟩ ⟨z, d'⟩)
      (finite_cover_of_zero_mem Z m inv_product_pos_and_le_inv_mul_pow hG.1) x) ∧
    (∀ x, x ≠ finite_cover_of_zero_mem Z m inv_product_pos_and_le_inv_mul_pow hG.1 → ∃ (y : linear_projection_condition Z m inv_product_pos_and_le_inv_mul_pow) (d : (matrix_directional_valuation_data p l hl Z m inv_product_pos_and_le_inv_mul_pow y).Dir),
      d ≠ none ∧ directional_continuity_condition p l hl Z m inv_product_pos_and_le_inv_mul_pow ⟨x, none⟩ ⟨y, d⟩ ∧ m - x.1.1 < m - y.1.1) ∧
    (∀ x (d : (matrix_directional_valuation_data p l hl Z m inv_product_pos_and_le_inv_mul_pow x).Dir) e', d ≠ none → directional_continuity_condition p l hl Z m inv_product_pos_and_le_inv_mul_pow ⟨x, d⟩ e' →
      e'.2 = none ∧ m - e'.1.1.1 < m - x.1.1) ∧
    (∀ x e', directional_continuity_condition p l hl Z m inv_product_pos_and_le_inv_mul_pow ⟨x, none⟩ e' → e'.2 ≠ none) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · suffices h : ∀ (n : ℕ) (x : linear_projection_condition Z m inv_product_pos_and_le_inv_mul_pow), x.1.1 = n →
        Relation.ReflTransGen (fun y z => ∃ d d', directional_continuity_condition p l hl Z m inv_product_pos_and_le_inv_mul_pow ⟨y, d⟩ ⟨z, d'⟩)
          (finite_cover_of_zero_mem Z m inv_product_pos_and_le_inv_mul_pow hG.1) x from fun x => h _ x rfl
    intro n
    induction n with
    | zero =>
      intro x hx
      obtain rfl := level_zero_eq_root hG x hx
      exact Relation.ReflTransGen.refl
    | succ i ih =>
      intro x hx
      obtain ⟨y, d, _, hd⟩ := exists_parent_vertex hG x i hx
      exact (ih y (by have := hd.1; omega)).tail ⟨d, none, Or.inl ⟨hd, rfl⟩⟩
  · intro x hx
    obtain ⟨i, hi⟩ : ∃ i, x.1.1 = i + 1 := by
      rcases h : x.1.1 with _ | i
      · exact absurd (level_zero_eq_root hG x h) hx
      · exact ⟨i, rfl⟩
    obtain ⟨y, d, hdn, hd⟩ := exists_parent_vertex hG x i hi
    refine ⟨y, d, hdn, Or.inr ⟨hd, rfl⟩, ?_⟩
    have := x.2.1
    have := hd.1
    omega
  · rintro x d e' hdn (⟨hd, he⟩ | ⟨_, hd⟩)
    · refine ⟨he, ?_⟩
      have h1 : e'.1.1.1 ≤ m := e'.1.2.1
      have h2 : e'.1.1.1 = x.1.1 + 1 := hd.1
      omega
    · exact absurd hd hdn
  · rintro x e' (⟨⟨_, z, hz, _⟩, _⟩ | ⟨⟨_, z, hz, _⟩, _⟩)
    · cases hz
    · rw [hz]
      exact Option.some_ne_none _

theorem finite_linear_projection {p : ℕ} [Fact p.Prime] (Z : Finset (matrices_over_subring p)) (m : ℕ) (inv_product_pos_and_le_inv_mul_pow : ℕ → matrices_over_subring p) :
    Finite (linear_projection_condition Z m inv_product_pos_and_le_inv_mul_pow) :=
  Finite.of_injective (β := Fin (m + 1) × Z)
    (fun x => (⟨x.1.1, Nat.lt_succ_of_le x.2.1⟩, ⟨x.1.2, x.2.2.1⟩)) (by
      rintro ⟨⟨j, a⟩, h⟩ ⟨⟨j', a'⟩, h'⟩ hh
      simp only [Prod.mk.injEq, Fin.mk.injEq, Subtype.mk.injEq] at hh
      obtain ⟨rfl, rfl⟩ := hh
      rfl)

def differentiable_at_of_commutes_with_i (p : ℕ) [Fact p.Prime] (l : matrices_over_subring p → matrices_over_subring p) (hl : is_continuous_matrix_operator p l) (base : Set (assemble_coefficient_data p))
    (valuation_monomial_lt_comparison : (assemble_coefficient_data p → assemble_coefficient_data p) → Set (assemble_coefficient_data p)) (Z : Finset (matrices_over_subring p)) (m : ℕ) (inv_product_pos_and_le_inv_mul_pow : ℕ → matrices_over_subring p)
    (hG : Num_100 p Z (fun b => valuation_monomial_lt_comparison (det_linear_evaluations_eq_det_mul_det l b)) m inv_product_pos_and_le_inv_mul_pow) (hB : finite_center_condition Z base) :
    Complex p (matrices_over_subring p) (assemble_coefficient_data p) (padic_field_derivation p) base valuation_monomial_lt_comparison where
  V := linear_projection_condition Z m inv_product_pos_and_le_inv_mul_pow
  finite := finite_linear_projection Z m inv_product_pos_and_le_inv_mul_pow
  root := finite_cover_of_zero_mem Z m inv_product_pos_and_le_inv_mul_pow hG.1
  S := matrix_directional_valuation_data p l hl Z m inv_product_pos_and_le_inv_mul_pow
  Edge := directional_continuity_condition p l hl Z m inv_product_pos_and_le_inv_mul_pow
  symm _ _ h := h.symm
  kinds x d := prime_power_sequence_condition p l hl base valuation_monomial_lt_comparison Z m inv_product_pos_and_le_inv_mul_pow hG hB x d
  edge e e' h := prime_power_window_valuation p l hl valuation_monomial_lt_comparison Z m inv_product_pos_and_le_inv_mul_pow hG e e' h
  conn := (valuation_cover_connectivity p l hl Z _ m inv_product_pos_and_le_inv_mul_pow hG).1

def valuation_cover_family (p : ℕ) [Fact p.Prime] (l : matrices_over_subring p → matrices_over_subring p) (hl : is_continuous_matrix_operator p l) (base : Set (assemble_coefficient_data p))
    (valuation_monomial_lt_comparison : (assemble_coefficient_data p → assemble_coefficient_data p) → Set (assemble_coefficient_data p)) (Z : Finset (matrices_over_subring p)) (m : ℕ) (inv_product_pos_and_le_inv_mul_pow : ℕ → matrices_over_subring p)
    (hG : Num_100 p Z (fun b => valuation_monomial_lt_comparison (det_linear_evaluations_eq_det_mul_det l b)) m inv_product_pos_and_le_inv_mul_pow) (hB : finite_center_condition Z base) :
    (differentiable_at_of_commutes_with_i p l hl base valuation_monomial_lt_comparison Z m inv_product_pos_and_le_inv_mul_pow hG hB).DirectedValuationComplex (Algebra.adjoin (matrices_over_subring p) {(RatFunc.X : assemble_coefficient_data p)}) where
  up _ := none
  height x := m - x.1.1
  exists_bounded_rational_representation x := (exists_congruent_matrix_approximation p l Z x.1.2 (inv_product_pos_and_le_inv_mul_pow x.1.1)).2.2.2.2.2.2.1
  top := (star_directional_order_estimate p l hl Z _ _ _).1 fun g hg σ hσ =>
    (hG.2.2.2.2 _ (representative_mem_and_dist_le _ hG.1).1 g hg σ hσ).2.1
  parent := (valuation_cover_connectivity p l hl Z _ m inv_product_pos_and_le_inv_mul_pow hG).2.1
  child := (valuation_cover_connectivity p l hl Z _ m inv_product_pos_and_le_inv_mul_pow hG).2.2.1
  edge_target_ne_up := (valuation_cover_connectivity p l hl Z _ m inv_product_pos_and_le_inv_mul_pow hG).2.2.2
  poly x g hg := by
    obtain ⟨h1, h2, h3⟩ := (exists_congruent_matrix_approximation p l Z x.1.2 (inv_product_pos_and_le_inv_mul_pow x.1.1)).2.2.2.2.2.2.2 g hg
    refine ⟨h1, h2 _, fun d => ⟨h2 _, ?_⟩⟩
    rcases d with _ | d
    · intro h
      exact absurd rfl h
    · intro _
      exact h3 _

end primitive_recursive_of_valuation

theorem primitive_recursive_of_valuation : archimedean_place_condition_1 := by
  intro hE p hp
  obtain ⟨l, hl⟩ := hE p
  refine ⟨w_arith.PolyValuations.primitive_recursive_of_valuation.padic_field_derivation p,
    (Classical.choose_spec (w_arith.PolyValuations.primitive_recursive_of_valuation.derivative_algebra_map p)).1, ?_⟩
  intro base valuation_monomial_lt_comparison hb ht
  obtain ⟨Z, m, inv_product_pos_and_le_inv_mul_pow, hB, hG⟩ := w_arith.PolyValuations.primitive_recursive_of_valuation.exists_prime_power_window_2 p base
    (fun b => valuation_monomial_lt_comparison (w_arith.PolyValuations.primitive_recursive_of_valuation.det_linear_evaluations_eq_det_mul_det l b)) hb (fun b => ht _)
  exact ⟨w_arith.PolyValuations.primitive_recursive_of_valuation.differentiable_at_of_commutes_with_i p l hl base valuation_monomial_lt_comparison Z m inv_product_pos_and_le_inv_mul_pow hG hB,
    ⟨w_arith.PolyValuations.primitive_recursive_of_valuation.valuation_cover_family p l hl base valuation_monomial_lt_comparison Z m inv_product_pos_and_le_inv_mul_pow hG hB⟩⟩

end w_arith.PolyValuations
