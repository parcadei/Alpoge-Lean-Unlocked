module
public import P.TendstoPeriodPolynomialValue_M46497

@[expose] public section

noncomputable section

namespace w_arith.AbelianHeights_1.PolynomialRestriction_4

open Matrix Complex MvPolynomial Filter Topology

def fourier_term {g : ℕ} (L : ℕ) (a : (upper_triangular_indices g → ℤ) → ℂ)
    (τ : Matrix (Fin g) (Fin g) ℂ) (T : upper_triangular_indices g → ℤ) : ℂ :=
  a T * exp (2 * Real.pi * I * (∑ p : upper_triangular_indices g, (T p : ℂ) * τ p.1.1 p.1.2) / L)

theorem fourier_index_diag_nonneg {g : ℕ} {T : upper_triangular_indices g → ℤ}
    (hT : admissible_fourier_index T) (i : Fin g) : 0 ≤ T ⟨(i, i), le_rfl⟩ := by
  have h := hT (Pi.single i 1)
  rw [Finset.sum_eq_single ⟨(i, i), le_rfl⟩] at h
  · simpa using h
  · intro q _ hq
    have hq' : ¬ (q.1.1 = i ∧ q.1.2 = i) := fun ⟨h1, h2⟩ => hq (Subtype.ext (Prod.ext h1 h2))
    by_cases h1 : q.1.1 = i
    · have h2 : q.1.2 ≠ i := fun h2 => hq' ⟨h1, h2⟩
      simp [Pi.single_apply, h2]
    · simp [Pi.single_apply, h1]
  · simp

theorem quadratic_sum_single_eq_diagonal {g : ℕ} (T : upper_triangular_indices g → ℤ) (i : Fin g) :
    ∑ q : upper_triangular_indices g, (T q : ℝ) * ((Pi.single i (1 : ℝ) : Fin g → ℝ) q.1.1 *
      (Pi.single i (1 : ℝ) : Fin g → ℝ) q.1.2) = T ⟨(i, i), le_rfl⟩ := by
  rw [Finset.sum_eq_single ⟨(i, i), le_rfl⟩]
  · simp
  · intro q _ hq
    have hq' : ¬ (q.1.1 = i ∧ q.1.2 = i) := fun ⟨h1, h2⟩ => hq (Subtype.ext (Prod.ext h1 h2))
    by_cases h1 : q.1.1 = i
    · have h2 : q.1.2 ≠ i := fun h2 => hq' ⟨h1, h2⟩
      simp [Pi.single_apply, h2]
    · simp [Pi.single_apply, h1]
  · simp

theorem triangular_single_pairing {g : ℕ} (T : upper_triangular_indices g → ℤ) (p : upper_triangular_indices g)
    (hp : p.1.1 ≠ p.1.2) :
    ∑ q : upper_triangular_indices g, (T q : ℝ) * ((Pi.single p.1.1 (1 : ℝ) : Fin g → ℝ) q.1.1 *
      (Pi.single p.1.2 (1 : ℝ) : Fin g → ℝ) q.1.2 + (Pi.single p.1.2 (1 : ℝ) : Fin g → ℝ) q.1.1 *
      (Pi.single p.1.1 (1 : ℝ) : Fin g → ℝ) q.1.2) = T p := by
  rw [Finset.sum_eq_single p]
  · simp [Ne.symm hp]
  · intro q _ hq
    have h1 : ¬ (q.1.1 = p.1.1 ∧ q.1.2 = p.1.2) := fun ⟨a, b⟩ => hq (Subtype.ext (Prod.ext a b))
    have h2 : ¬ (q.1.1 = p.1.2 ∧ q.1.2 = p.1.1) := fun ⟨a, b⟩ =>
      hp (le_antisymm p.2 (by rw [← a, ← b]; exact q.2))
    simp only [Pi.single_apply]
    split_ifs <;> simp_all
  · simp

theorem slope_zero_of_affine_nonnegative {b : ℤ} {d : ℝ} (h : ∀ s : ℝ, 0 ≤ s * b + d) :
    b = 0 := by
  by_contra hb
  have h1 : (1 : ℝ) ≤ (b : ℝ) ^ 2 := by
    have : (1 : ℤ) ≤ b ^ 2 := by rcases lt_or_gt_of_ne hb with h | h <;> nlinarith
    exact_mod_cast this
  nlinarith [h 0, h (-(d + 1) * b)]

theorem triangular_entry_eq_zero {g : ℕ} {T : upper_triangular_indices g → ℤ} (hT : admissible_fourier_index T)
    {j : Fin g} (hj : T ⟨(j, j), le_rfl⟩ = 0) (p : upper_triangular_indices g) (hp : p.1.1 = j ∨ p.1.2 = j) :
    T p = 0 := by
  rcases eq_or_ne p.1.1 p.1.2 with hpp | hpp
  · have : p = ⟨(j, j), le_rfl⟩ := by
      apply Subtype.ext
      rcases hp with h | h
      · exact Prod.ext h (hpp ▸ h)
      · exact Prod.ext (hpp.trans h) h
    rw [this]; exact hj
  · set u : Fin g → ℝ := Pi.single p.1.1 1
    set v : Fin g → ℝ := Pi.single p.1.2 1
    have parabolic_lie_automorphism_exp_of_nilpotent_ad : ∀ α β : ℝ, ∑ q : upper_triangular_indices g, (T q : ℝ) * (α • u + β • v) q.1.1 *
        (α • u + β • v) q.1.2 = α ^ 2 * T ⟨(p.1.1, p.1.1), le_rfl⟩ + α * β * T p +
          β ^ 2 * T ⟨(p.1.2, p.1.2), le_rfl⟩ := by
      intro α β
      rw [← quadratic_sum_single_eq_diagonal T p.1.1, ← triangular_single_pairing T p hpp, ← quadratic_sum_single_eq_diagonal T p.1.2,
        Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib,
        ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun q _ => ?_
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, u, v]
      ring
    rcases hp with h | h
    · have h0 : (⟨(p.1.1, p.1.1), le_rfl⟩ : upper_triangular_indices g) = ⟨(j, j), le_rfl⟩ :=
        Subtype.ext (by simp [h])
      refine slope_zero_of_affine_nonnegative (d := T ⟨(p.1.2, p.1.2), le_rfl⟩) fun s => ?_
      have := hT (s • u + (1 : ℝ) • v)
      rw [parabolic_lie_automorphism_exp_of_nilpotent_ad, h0, hj] at this
      simpa using this
    · have h0 : (⟨(p.1.2, p.1.2), le_rfl⟩ : upper_triangular_indices g) = ⟨(j, j), le_rfl⟩ :=
        Subtype.ext (by simp [h])
      refine slope_zero_of_affine_nonnegative (d := T ⟨(p.1.1, p.1.1), le_rfl⟩) fun s => ?_
      have := hT ((1 : ℝ) • u + s • v)
      rw [parabolic_lie_automorphism_exp_of_nilpotent_ad, h0, hj] at this
      simp at this
      linarith

theorem fourier_term_diagonal_shift {g : ℕ} (L : ℕ) (a : (upper_triangular_indices g → ℤ) → ℂ)
    (τ : Matrix (Fin g) (Fin g) ℂ) (T : upper_triangular_indices g → ℤ) (j : Fin g) (y : ℝ) :
    fourier_term L a (period_diagonal_shift τ j y) T =
      (Real.exp (-(2 * Real.pi * (T ⟨(j, j), le_rfl⟩ : ℝ) * y) / L) : ℂ) *
        fourier_term L a τ T := by
  have hsum : ∑ p : upper_triangular_indices g, (T p : ℂ) * period_diagonal_shift τ j y p.1.1 p.1.2 =
      ∑ p : upper_triangular_indices g, (T p : ℂ) * τ p.1.1 p.1.2 +
        (T ⟨(j, j), le_rfl⟩ : ℂ) * ((y : ℂ) * I) := by
    simp only [period_diagonal_shift, Matrix.add_apply, mul_add, Finset.sum_add_distrib]
    congr 1
    rw [Finset.sum_eq_single ⟨(j, j), le_rfl⟩]
    · simp
    · intro q _ hq
      have hq' : ¬ (j = q.1.1 ∧ j = q.1.2) := fun ⟨h1, h2⟩ =>
        hq (Subtype.ext (Prod.ext h1.symm h2.symm))
      simp [hq']
    · simp
  unfold fourier_term
  rw [hsum]
  have he : 2 * Real.pi * I * (∑ p : upper_triangular_indices g, (T p : ℂ) * τ p.1.1 p.1.2 +
      (T ⟨(j, j), le_rfl⟩ : ℂ) * ((y : ℂ) * I)) / L =
      2 * Real.pi * I * (∑ p : upper_triangular_indices g, (T p : ℂ) * τ p.1.1 p.1.2) / L +
        ((-(2 * Real.pi * (T ⟨(j, j), le_rfl⟩ : ℝ) * y) / L : ℝ) : ℂ) := by
    push_cast
    ring_nf
    rw [I_sq]
    ring
  rw [he, Complex.exp_add, Complex.ofReal_exp]
  ring

theorem fourier_sum_diagonal_shift {g L : ℕ} (hL : 0 < L) {a : (upper_triangular_indices g → ℤ) → ℂ}
    (ha : ∀ T, a T ≠ 0 → admissible_fourier_index T) {F : Matrix (Fin g) (Fin g) ℂ → ℂ}
    (hF : ∀ τ, Siegel_1 τ → HasSum (fourier_term L a τ) (F τ)) {τ : Matrix (Fin g) (Fin g) ℂ}
    (hτ : Siegel_1 τ) (j : Fin g) :
    Tendsto (fun y : ℝ => F (period_diagonal_shift τ j y)) atTop
      (𝓝 (∑' T, if T ⟨(j, j), le_rfl⟩ = 0 then fourier_term L a τ T else 0)) := by
  have h_loc_438 : Summable fun T => ‖fourier_term L a τ T‖ :=
    summable_norm_iff.mpr (hF τ hτ).summable
  have hL' : (0 : ℝ) < L := by exact_mod_cast hL
  have hlim := tendsto_tsum_of_dominated_convergence
    (𝓕 := atTop) (f := fun y T => fourier_term L a (period_diagonal_shift τ j y) T)
    (g := fun T => if T ⟨(j, j), le_rfl⟩ = 0 then fourier_term L a τ T else 0) h_loc_438 ?_ ?_
  · refine hlim.congr' ?_
    filter_upwards [eventually_ge_atTop 0] with y hy
    exact (hF _ (siegel_diagonal_shift hτ j hy)).tsum_eq
  · intro T
    by_cases ha0 : a T = 0
    · simp [fourier_term, ha0]
    · have hd := fourier_index_diag_nonneg (ha T ha0) j
      simp only [fourier_term_diagonal_shift]
      split_ifs with h0
      · simp [h0]
      · have hpos : (0 : ℝ) < T ⟨(j, j), le_rfl⟩ := by exact_mod_cast lt_of_le_of_ne hd (Ne.symm h0)
        have hk : 0 < 2 * Real.pi * (T ⟨(j, j), le_rfl⟩ : ℝ) / L := by positivity
        have coefficient_linear_map_3 : Tendsto (fun y : ℝ => -(2 * Real.pi * (T ⟨(j, j), le_rfl⟩ : ℝ) * y) / L)
            atTop atBot := by
          refine (tendsto_neg_atTop_atBot.comp ((tendsto_id (α := ℝ)).const_mul_atTop hk)).congr
            fun y => ?_
          simp only [Function.comp_apply, id]
          ring
        have parabolic_lie_automorphism_exp_of_nilpotent_ad := (Complex.continuous_ofReal.tendsto 0).comp (Real.tendsto_exp_atBot.comp coefficient_linear_map_3)
        simpa using parabolic_lie_automorphism_exp_of_nilpotent_ad.mul_const (fourier_term L a τ T)
  · filter_upwards [eventually_ge_atTop 0] with y hy T
    rw [fourier_term_diagonal_shift, norm_mul]
    by_cases ha0 : a T = 0
    · simp [fourier_term, ha0]
    · have hd : (0 : ℝ) ≤ T ⟨(j, j), le_rfl⟩ := by
        exact_mod_cast fourier_index_diag_nonneg (ha T ha0) j
      have h1 : ‖(Real.exp (-(2 * Real.pi * (T ⟨(j, j), le_rfl⟩ : ℝ) * y) / L) : ℂ)‖ ≤ 1 := by
        rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _),
          Real.exp_le_one_iff]
        exact div_nonpos_of_nonpos_of_nonneg
          (neg_nonpos.mpr (mul_nonneg (mul_nonneg (by positivity) hd) hy)) hL'.le
      exact mul_le_of_le_one_left (norm_nonneg _) h1



def insert_period_coordinate {g : ℕ} (j : Fin (g + 1)) (τ' : Matrix (Fin g) (Fin g) ℂ) :
    Matrix (Fin (g + 1)) (Fin (g + 1)) ℂ :=
  Matrix.of fun a b => (finSuccEquiv' j a).elim ((finSuccEquiv' j b).elim I fun _ => 0)
    fun i => (finSuccEquiv' j b).elim 0 fun k => τ' i k

theorem siegel_insert_coordinate {g : ℕ} (j : Fin (g + 1)) {τ' : Matrix (Fin g) (Fin g) ℂ}
    (hτ' : Siegel_1 τ') : Siegel_1 (insert_period_coordinate j τ') := by
  classical
  have h_loc_15441 : insert_period_coordinate j τ' j j = I := by simp [insert_period_coordinate, finSuccEquiv'_at]
  have hjk : ∀ k, insert_period_coordinate j τ' j (j.succAbove k) = 0 := by
    intro k; simp [insert_period_coordinate, finSuccEquiv'_at, finSuccEquiv'_succAbove]
  have hkj : ∀ k, insert_period_coordinate j τ' (j.succAbove k) j = 0 := by
    intro k; simp [insert_period_coordinate, finSuccEquiv'_at, finSuccEquiv'_succAbove]
  have hik : ∀ i k, insert_period_coordinate j τ' (j.succAbove i) (j.succAbove k) = τ' i k := by
    intro i k; simp [insert_period_coordinate, finSuccEquiv'_succAbove]
  refine ⟨?_, ?_⟩
  · refine Matrix.IsSymm.ext fun a b => ?_
    induction a using Fin.succAboveCases j with
    | x =>
      induction b using Fin.succAboveCases j with
      | x => rfl
      | p k => rw [hjk, hkj]
    | p i =>
      induction b using Fin.succAboveCases j with
      | x => rw [hjk, hkj]
      | p k => rw [hik, hik, hτ'.1.apply]
  · rw [Matrix.posDef_iff_dotProduct_mulVec]
    refine ⟨?_, fun x hx => ?_⟩
    · refine Matrix.IsHermitian.ext fun a b => ?_
      simp only [Matrix.map_apply, star_trivial]
      induction a using Fin.succAboveCases j with
      | x =>
        induction b using Fin.succAboveCases j with
        | x => rfl
        | p k => rw [hjk, hkj]
      | p i =>
        induction b using Fin.succAboveCases j with
        | x => rw [hjk, hkj]
        | p k => rw [hik, hik, hτ'.1.apply]
    · have hq : star x ⬝ᵥ ((insert_period_coordinate j τ').map Complex.im *ᵥ x) =
          x j * x j + star (x ∘ j.succAbove) ⬝ᵥ
            ((τ'.map Complex.im) *ᵥ (x ∘ j.succAbove)) := by
        simp only [dotProduct, mulVec, star_trivial, Matrix.map_apply, Function.comp_apply,
          Fin.sum_univ_succAbove _ j, h_loc_15441, hjk, hkj, hik]
        simp
      rw [hq]
      by_cases hx' : x ∘ j.succAbove = 0
      · have hxj : x j ≠ 0 := by
          intro h0
          apply hx
          funext a
          induction a using Fin.succAboveCases j with
          | x => exact h0
          | p i => exact congrFun hx' i
        rw [hx']
        simp only [Matrix.mulVec_zero, dotProduct_zero, add_zero]
        exact mul_self_pos.mpr hxj
      · exact add_pos_of_nonneg_of_pos (mul_self_nonneg _) (hτ'.2.dotProduct_mulVec_pos hx')

theorem principal_minor_insert {g : ℕ} (j : Fin (g + 1)) (τ' : Matrix (Fin g) (Fin g) ℂ) :
    principal_minor_matrix j (insert_period_coordinate j τ') = τ' := by
  ext i k
  simp [principal_minor_matrix, insert_period_coordinate, finSuccEquiv'_succAbove]

def insert_triangular_index_1 {g : ℕ} (j : Fin (g + 1)) (T : upper_triangular_indices g → ℤ) :
    upper_triangular_indices (g + 1) → ℤ :=
  fun p => (finSuccEquiv' j p.1.1).elim 0 fun i => (finSuccEquiv' j p.1.2).elim 0 fun k =>
    if h : i ≤ k then T ⟨(i, k), h⟩ else 0

def insert_triangular_index {g : ℕ} (j : Fin (g + 1)) (q : upper_triangular_indices g) : upper_triangular_indices (g + 1) :=
  ⟨(j.succAbove q.1.1, j.succAbove q.1.2), Fin.succAbove_le_succAbove_iff.2 q.2⟩

theorem injective_index_inclusion {g : ℕ} (j : Fin (g + 1)) :
    Function.Injective (insert_triangular_index (g := g) j) := by
  intro q q' h
  have h1 := congrArg (fun p : upper_triangular_indices (g + 1) => p.1.1) h
  have h2 := congrArg (fun p : upper_triangular_indices (g + 1) => p.1.2) h
  simp only [insert_triangular_index] at h1 h2
  exact Subtype.ext (Prod.ext (Fin.succAbove_right_injective h1)
    (Fin.succAbove_right_injective h2))

theorem index_outside_range_contains_deleted_index {g : ℕ} (j : Fin (g + 1))
    {p : upper_triangular_indices (g + 1)} (hp : p ∉ Set.range (insert_triangular_index j)) : p.1.1 = j ∨ p.1.2 = j := by
  by_cases h1 : p.1.1 = j
  · exact Or.inl h1
  by_cases h2 : p.1.2 = j
  · exact Or.inr h2
  exfalso
  obtain ⟨i, hi⟩ := Fin.exists_succAbove_eq h1
  obtain ⟨k, hk⟩ := Fin.exists_succAbove_eq h2
  have hik : i ≤ k := Fin.succAbove_le_succAbove_iff.1 (by rw [hi, hk]; exact p.2)
  exact hp ⟨⟨(i, k), hik⟩, Subtype.ext (Prod.ext hi hk)⟩

theorem upper_triangular_index_apply {g : ℕ} (j : Fin (g + 1)) (T : upper_triangular_indices g → ℤ)
    (q : upper_triangular_indices g) : insert_triangular_index_1 j T (insert_triangular_index j q) = T q := by
  simp only [insert_triangular_index_1, insert_triangular_index, finSuccEquiv'_succAbove, Option.elim_some]
  split_ifs with h
  · rfl
  · exact absurd q.2 h

theorem extended_index_zero_outside_range {g : ℕ} (j : Fin (g + 1))
    (T : upper_triangular_indices g → ℤ) {p : upper_triangular_indices (g + 1)} (hp : p ∉ Set.range (insert_triangular_index j)) :
    insert_triangular_index_1 j T p = 0 := by
  rcases index_outside_range_contains_deleted_index j hp with h | h
  · simp only [insert_triangular_index_1, h, finSuccEquiv'_at, Option.elim_none]
  · simp only [insert_triangular_index_1, h, finSuccEquiv'_at, Option.elim_none]
    cases finSuccEquiv' j p.1.1 <;> rfl

theorem sum_extended_upper_triangular_indices {g : ℕ} {R : Type*} [CommRing R] (j : Fin (g + 1))
    (T : upper_triangular_indices g → ℤ) (φ : Fin (g + 1) → Fin (g + 1) → R) :
    ∑ p : upper_triangular_indices (g + 1), (insert_triangular_index_1 j T p : R) * φ p.1.1 p.1.2 =
      ∑ q : upper_triangular_indices g, (T q : R) * φ (j.succAbove q.1.1) (j.succAbove q.1.2) := by
  symm
  refine Fintype.sum_of_injective (insert_triangular_index j) (injective_index_inclusion j) _ _ ?_ ?_
  · intro p hp
    simp [extended_index_zero_outside_range j T hp]
  · intro q
    rw [upper_triangular_index_apply]
    rfl

theorem injective_triangular_inclusion {g : ℕ} (j : Fin (g + 1)) :
    Function.Injective (insert_triangular_index_1 (g := g) j) := by
  intro T T' h
  funext q
  rw [← upper_triangular_index_apply j T q, ← upper_triangular_index_apply j T' q, h]

theorem fourier_sum_restrict_coordinate {g L : ℕ} {t : ℝ} {a : (upper_triangular_indices (g + 1) → ℤ) → ℂ}
    (ha : ∀ T, a T ≠ 0 → admissible_fourier_index T ∧ t ≤ triangular_index_weight T)
    {F : Matrix (Fin (g + 1)) (Fin (g + 1)) ℂ → ℂ}
    (hF : ∀ τ, Siegel_1 τ → HasSum (fourier_term L a τ) (F τ)) (j : Fin (g + 1))
    {F' : Matrix (Fin g) (Fin g) ℂ → ℂ}
    (hF' : ∀ τ, Siegel_1 τ →
      (∑' T, if T ⟨(j, j), le_rfl⟩ = 0 then fourier_term L a τ T else 0) = F' (principal_minor_matrix j τ)) :
    period_growth_condition_2 g L t F' := by
  have h_loc_15441 : ∀ T' : upper_triangular_indices g → ℤ, insert_triangular_index_1 j T' ⟨(j, j), le_rfl⟩ = 0 := by
    intro T'
    simp only [insert_triangular_index_1, finSuccEquiv'_at, Option.elim_none]
  refine ⟨fun T' => a (insert_triangular_index_1 j T'), fun T' hT' => ?_, fun τ' hτ' => ?_⟩
  · obtain ⟨h_loc_19974, trace_bound_of_entry_bounds⟩ := ha _ hT'
    refine ⟨fun x' => ?_, ?_⟩
    · have key := sum_extended_upper_triangular_indices (R := ℝ) j T'
        (fun a b => (finSuccEquiv' j a).elim 0 x' * (finSuccEquiv' j b).elim 0 x')
      have h0 := h_loc_19974 (fun b => (finSuccEquiv' j b).elim 0 x')
      simp only [finSuccEquiv'_succAbove, Option.elim_some] at key
      simp only [mul_assoc] at h0 ⊢
      rw [key] at h0
      exact h0
    · have htrace : triangular_index_weight (insert_triangular_index_1 j T') = triangular_index_weight T' := by
        unfold triangular_index_weight
        rw [Fin.sum_univ_succAbove _ j, h_loc_15441, zero_add]
        exact Finset.sum_congr rfl fun i _ => upper_triangular_index_apply j T' ⟨(i, i), le_rfl⟩
      rw [← htrace]
      exact trace_bound_of_entry_bounds
  · set τ := insert_period_coordinate j τ' with h_arg_5288
    have hτ : Siegel_1 τ := siegel_insert_coordinate j hτ'
    have hm : ∀ i k, τ (j.succAbove i) (j.succAbove k) = τ' i k := fun i k =>
      congrFun (congrFun (principal_minor_insert j τ') i) k
    have e := hF' τ hτ
    rw [h_arg_5288, principal_minor_insert] at e
    have hs : Summable (fun T => if T ⟨(j, j), le_rfl⟩ = 0 then fourier_term L a τ T else 0) := by
      have := (hF τ hτ).summable.indicator {T | T ⟨(j, j), le_rfl⟩ = 0}
      convert this using 1
      funext T
      simp [Set.indicator_apply]
    have hsum : HasSum (fun T => if T ⟨(j, j), le_rfl⟩ = 0 then fourier_term L a τ T else 0)
        (F' τ') := by
      rw [← e]
      exact hs.hasSum
    have hoff : ∀ T ∉ Set.range (insert_triangular_index_1 j),
        (if T ⟨(j, j), le_rfl⟩ = 0 then fourier_term L a τ T else 0) = 0 := by
      intro T hT
      split_ifs with h
      · by_cases ha0 : a T = 0
        · simp [fourier_term, ha0]
        · exfalso
          apply hT
          refine ⟨T ∘ insert_triangular_index j, ?_⟩
          funext p
          by_cases hp : p ∈ Set.range (insert_triangular_index j)
          · obtain ⟨q, rfl⟩ := hp
            rw [upper_triangular_index_apply]
            rfl
          · rw [extended_index_zero_outside_range j _ hp]
            exact (triangular_entry_eq_zero (ha T ha0).1 h p
              (index_outside_range_contains_deleted_index j hp)).symm
      · rfl
    have := ((injective_triangular_inclusion j).hasSum_iff hoff).2 hsum
    convert this using 1
    funext T'
    simp only [Function.comp_apply, h_loc_15441, ↓reduceIte, fourier_term]
    congr 4
    rw [sum_extended_upper_triangular_indices (R := ℂ) j T' (fun a b => τ a b)]
    simp only [hm]

def frame_coordinate_specialization {g M : ℕ} (j : Fin (g + 1))
    (σ : Der_100 (g + 1) M ≃ Der_100 (g + 1) M) (ζ : Der_100 (g + 1) M → ℂ)
    (G : MvPolynomial (Der_100 (g + 1) M ⊕ Frame (g + 1) M) ℂ) :
    MvPolynomial (Der_100 g M) ℂ :=
  aeval (Sum.elim (fun c => if ((σ c).1 j : ℕ) = 0 then C (ζ c) * X (delete_rank_coordinate j (σ c))
    else 0) fun _ => 0) G

def split_level_equiv {g M : ℕ} (j : Fin (g + 1)) :
    Der_100 (g + 1) M ≃ (Fin M × Fin M) × Der_100 g M where
  toFun d := ((d.1 j, d.2 j), delete_rank_coordinate j d)
  invFun q := (Fin.insertNth j q.1.1 q.2.1, Fin.insertNth j q.1.2 q.2.2)
  left_inv d := by
    obtain ⟨a, b⟩ := d
    ext i <;> induction i using Fin.succAboveCases j <;> simp [delete_rank_coordinate]
  right_inv q := by
    obtain ⟨⟨x, y⟩, a, b⟩ := q
    simp [delete_rank_coordinate, Function.comp_def]

def translate_level_equiv {g M : ℕ} (j : Fin (g + 1)) (σ' : Der_100 g M ≃ Der_100 g M) :
    Der_100 (g + 1) M ≃ Der_100 (g + 1) M :=
  ((split_level_equiv j).trans (Equiv.prodShear (Equiv.refl _)
    fun p => if (p.1 : ℕ) = 0 then σ' else Equiv.refl _)).trans (split_level_equiv j).symm

theorem lift_permutation_commutes_projection {g M : ℕ} (j : Fin (g + 1))
    (σ' : Der_100 g M ≃ Der_100 g M) (d : Der_100 (g + 1) M) :
    (translate_level_equiv j σ' d).1 j = d.1 j ∧
      ((d.1 j : ℕ) = 0 → delete_rank_coordinate j (translate_level_equiv j σ' d) = σ' (delete_rank_coordinate j d)) := by
  have h : split_level_equiv j (translate_level_equiv j σ' d) =
      ((d.1 j, d.2 j), if (d.1 j : ℕ) = 0 then σ' (delete_rank_coordinate j d) else delete_rank_coordinate j d) := by
    simp only [translate_level_equiv, Equiv.trans_apply, Equiv.apply_symm_apply]
    simp only [split_level_equiv, Equiv.coe_fn_mk, Equiv.prodShear_apply, Equiv.coe_refl, id]
    split_ifs <;> rfl
  refine ⟨congrArg (fun q => q.1.1) h, fun hd => ?_⟩
  have h2 := congrArg Prod.snd h
  simpa [hd, split_level_equiv] using h2

theorem weighted_homogeneous_restriction {g M k : ℕ} (j : Fin (g + 1))
    (σ : Der_100 (g + 1) M ≃ Der_100 (g + 1) M) (ζ : Der_100 (g + 1) M → ℂ)
    {G : MvPolynomial (Der_100 (g + 1) M ⊕ Frame (g + 1) M) ℂ}
    (hG : G.IsWeightedHomogeneous (frame_index_degree (g + 1) M) k) :
    (frame_coordinate_specialization j σ ζ G).IsHomogeneous k := by
  classical
  set s : Der_100 (g + 1) M ⊕ Frame (g + 1) M → MvPolynomial (Der_100 g M) ℂ :=
    Sum.elim (fun c => if ((σ c).1 j : ℕ) = 0 then C (ζ c) * X (delete_rank_coordinate j (σ c)) else 0)
      fun _ => 0 with hs
  have intermediate_field_valuation_condition_holds_3 : ∀ v, (s v).IsHomogeneous (frame_index_degree (g + 1) M v) := by
    rintro (c | f)
    · simp only [hs, Sum.elim_inl, frame_index_degree]
      split_ifs
      · exact isHomogeneous_C_mul_X _ _
      · exact isHomogeneous_zero _ _ _
    · exact isHomogeneous_zero _ _ _
  unfold frame_coordinate_specialization
  rw [← hs, G.as_sum, map_sum]
  refine IsHomogeneous.sum _ _ _ fun d hd => ?_
  rw [aeval_monomial]
  have hw := hG (mem_support_iff.mp hd)
  have height_bound_prod : (d.prod fun v e => s v ^ e).IsHomogeneous
      (d.sum fun v e => e * frame_index_degree (g + 1) M v) := by
    unfold Finsupp.prod Finsupp.sum
    refine IsHomogeneous.prod _ _ _ fun v _ => ?_
    simpa [mul_comm] using (intermediate_field_valuation_condition_holds_3 v).pow (d v)
  have hk : (d.sum fun v e => e * frame_index_degree (g + 1) M v) = k := by
    rw [← hw, Finsupp.weight_apply]
    simp [smul_eq_mul]
  rw [hk] at height_bound_prod
  simpa [algebraMap_eq] using height_bound_prod.C_mul (G.coeff d)

theorem eval_specialized_theta_polynomial {g M : ℕ} (j : Fin (g + 1))
    (σ : Der_100 (g + 1) M ≃ Der_100 (g + 1) M) (ζ : Der_100 (g + 1) M → ℂ)
    (G : MvPolynomial (Der_100 (g + 1) M ⊕ Frame (g + 1) M) ℂ)
    (x : Der_100 g M → ℂ) :
    eval x (frame_coordinate_specialization j σ ζ G) = aeval (Sum.elim (fun c => ζ c *
      if ((σ c).1 j : ℕ) = 0 then x (delete_rank_coordinate j (σ c)) else 0) fun _ => 0) G := by
  unfold frame_coordinate_specialization
  change aeval x (aeval _ G) = _
  rw [comp_aeval_apply]
  refine congrArg (fun s => aeval s G) (funext fun v => ?_)
  rcases v with c | f
  · simp only [Sum.elim_inl]
    split_ifs <;> simp
  · simp

theorem frame_root_of_unity_transform {g M : ℕ} (j : Fin (g + 1))
    (σ : Der_100 (g + 1) M ≃ Der_100 (g + 1) M) (ζ : Der_100 (g + 1) M → ℂ)
    (hζ : ∀ c, ζ c ^ (8 * M ^ 2) = 1) (σ' : Der_100 g M ≃ Der_100 g M)
    (ζ' : Der_100 g M → ℂ) (hζ' : ∀ c, ζ' c ^ (8 * M ^ 2) = 1)
    (G : MvPolynomial (Der_100 (g + 1) M ⊕ Frame (g + 1) M) ℂ) :
    ∃ (σ₁ : Der_100 (g + 1) M ≃ Der_100 (g + 1) M)
      (ζ₁ : Der_100 (g + 1) M → ℂ), (∀ c, ζ₁ c ^ (8 * M ^ 2) = 1) ∧
      ∀ τ' : Matrix (Fin g) (Fin g) ℂ, aeval (frame_evaluation_point j σ₁ ζ₁ τ') G =
        eval (fun c => ζ' c * theta_value_at_level M τ' (σ' c)) (frame_coordinate_specialization j σ ζ G) := by
  refine ⟨σ.trans (translate_level_equiv j σ'), fun c => ζ c *
    if ((σ c).1 j : ℕ) = 0 then ζ' (delete_rank_coordinate j (σ c)) else 1, fun c => ?_, fun τ' => ?_⟩
  · rw [mul_pow, hζ]
    split_ifs
    · rw [hζ', one_mul]
    · rw [one_pow, one_mul]
  · rw [eval_specialized_theta_polynomial]
    refine congrArg (fun s => aeval s G) (funext fun v => ?_)
    rcases v with c | f
    · obtain ⟨h1, h2⟩ := lift_permutation_commutes_projection j σ' (σ c)
      simp only [frame_evaluation_point, Sum.elim_inl, Equiv.trans_apply, h1]
      split_ifs with hc
      · rw [h2 hc]
        ring
      · ring
    · simp [frame_evaluation_point]

end w_arith.AbelianHeights_1.PolynomialRestriction_4
