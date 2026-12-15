module
public import P.BoundedDegreeValues_M35595
public import P.AbsIntCastLe_M30751
public import P.HeightMulLe_M99787
public import P.BombieriLangHeightConjectureHolds_M88644
public import P.Jump_M35996

@[expose] public section

noncomputable section
namespace Corollaries_1.Curves_1.NumberFieldMvPolynomial
open NumberField Module Polynomial w_arith.V.EffectiveForm_1 AbcStatement_1 UniqueFactorizationMonoid

section Radical
variable {F : Type} [Field F] [DecidableEq F]

theorem radical_monic_1 (a : F[X]) : (radical a).Monic := by
  unfold radical
  refine monic_prod_of_monic _ _ fun p hp => ?_
  rw [mem_primeFactors] at hp
  rw [← normalize_normalized_factor p hp]
  exact monic_normalize (prime_of_normalized_factor p hp).ne_zero

theorem dvd_radical_pow_nat_degree :
    ∀ (n : ℕ) (a : F[X]), a ≠ 0 → a.natDegree = n → a ∣ radical a ^ n := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro a ha h
  by_cases hu : IsUnit a
  · exact hu.dvd
  have hr : ¬ IsUnit (radical a) := by
    obtain ⟨p, hp, hpa⟩ := WfDvdMonoid.exists_irreducible_factor hu ha
    intro h'
    exact hp.not_isUnit (isUnit_of_dvd_unit ((dvd_radical_iff_of_irreducible hp ha).2 hpa) h')
  have has_matrix_derivative_at_ratio : EuclideanDomain.divRadical a ≠ 0 := EuclideanDomain.divRadical_ne_zero ha
  have exists_weighted_homogeneous_monic_relation : (radical a).natDegree + (EuclideanDomain.divRadical a).natDegree = n := by
    rw [← h, ← natDegree_mul radical_ne_zero has_matrix_derivative_at_ratio, EuclideanDomain.radical_mul_divRadical]
  have hpos : 0 < (radical a).natDegree := by
    rcases Nat.eq_zero_or_pos (radical a).natDegree with h0 | h0
    · exact absurd ((eq_one_of_monic_natDegree_zero (radical_monic_1 a) h0) ▸ isUnit_one) hr
    · exact h0
  have h1 := ih _ (by omega) _ has_matrix_derivative_at_ratio rfl
  have h2 : radical (EuclideanDomain.divRadical a) ∣ radical a :=
    radical_dvd_radical (EuclideanDomain.divRadical_dvd_self a) ha
  calc a = radical a * EuclideanDomain.divRadical a :=
        EuclideanDomain.radical_mul_divRadical.symm
    _ ∣ radical a * radical a ^ (EuclideanDomain.divRadical a).natDegree :=
        mul_dvd_mul_left _ (h1.trans (pow_dvd_pow_of_dvd h2 _))
    _ = radical a ^ ((EuclideanDomain.divRadical a).natDegree + 1) := by ring
    _ ∣ radical a ^ n := pow_dvd_pow _ (by omega)

theorem radical_dvd_of_derivative_relation [CharZero F] (a : F[X]) :
    ∀ r q : F[X], r * derivative a = q * a → radical a ∣ r := by
  induction a using induction_on_coprime with
  | h0 => intro r q _; simp
  | @h1 x hx => intro r q _; simp [radical_of_isUnit hx]
  | @hpr p i hp =>
    intro r q hrq
    cases i with
    | zero => simp
    | succ j =>
      rw [radical_pow_of_prime hp j.succ_ne_zero, normalize_dvd_iff]
      rw [derivative_pow_succ] at hrq
      have hpj : p ^ j ≠ 0 := pow_ne_zero _ hp.ne_zero
      have h' : r * (C ((j : F) + 1) * derivative p) = q * p := by
        apply mul_right_cancel₀ hpj
        linear_combination hrq
      have hdvd : p ∣ r * (C ((j : F) + 1) * derivative p) := h' ▸ dvd_mul_left p q
      rcases hp.dvd_or_dvd hdvd with h | h
      · exact h
      rcases hp.dvd_or_dvd h with h | h
      · exact absurd (isUnit_of_dvd_unit h (isUnit_C.mpr (IsUnit.mk0 _
          (Nat.cast_add_one_ne_zero j)))) hp.not_isUnit
      · exfalso
        have exists_weighted_homogeneous_monic_relation : 0 < p.natDegree :=
          natDegree_pos_iff_degree_pos.mpr (degree_pos_of_irreducible hp.irreducible)
        have has_matrix_derivative_at_ratio : derivative p ≠ 0 := fun h0 =>
          exists_weighted_homogeneous_monic_relation.ne' (derivative_eq_zero.mp h0)
        exact absurd (natDegree_le_of_dvd h has_matrix_derivative_at_ratio) (not_le.mpr (natDegree_derivative_lt exists_weighted_homogeneous_monic_relation.ne'))
  | @hcp x y hpxy hx hy =>
    intro r q hrq
    have hc : IsCoprime x y := isRelPrime_iff_isCoprime.mp hpxy
    rw [derivative_mul] at hrq
    rw [radical_mul hpxy]
    have hrx : radical x ∣ r := by
      have := hx (r * y) (q * y - r * derivative y) (by linear_combination hrq)
      exact (hc.of_isCoprime_of_dvd_left radical_dvd_self).dvd_of_dvd_mul_right this
    have h_loc_23522 : radical y ∣ r := by
      have := hy (r * x) (q * x - r * derivative x) (by linear_combination hrq)
      exact (hc.symm.of_isCoprime_of_dvd_left radical_dvd_self).dvd_of_dvd_mul_right this
    exact ((hc.of_isCoprime_of_dvd_left radical_dvd_self).of_isCoprime_of_dvd_right
      radical_dvd_self).mul_dvd hrx h_loc_23522

end Radical

section number_field_zeta_condition
variable {F : Type} [Field F] [NumberField F]

theorem coordinate_height_le_vector_height {n : ℕ} (x : Fin n → F) (i : Fin n) :
    ht (x i) ≤ dedekind_domain_field_condition_2.tuple_height_1 x := by
  unfold dedekind_domain_field_condition_2.tuple_height_1 ht
  gcongr
  rw [Height.logHeight₁_eq_logHeight]
  have h : ![x i, 1] = (Fin.cons (α := fun _ => F) 1 x) ∘ ![i.succ, 0] := by
    ext j; fin_cases j <;> simp
  rw [h]
  exact Height.logHeight_comp_le _ _

theorem height_aeval_le_1 {κ : Type} [Fintype κ] {b : ℕ} {Q : MvPolynomial κ ℤ}
    (hQ : Bounded_1 b Q) (z : κ → F) :
    ht (MvPolynomial.aeval z Q) ≤ has_equivariant_lift.arithmetic_size_bound 1 b * (∑ c, ht (z c) + 1) := by
  have hpos : 0 ≤ (has_equivariant_lift.arithmetic_size_bound 1 b : ℝ) * (∑ c, ht (z c) + 1) := by
    have := Finset.sum_nonneg fun c (_ : c ∈ Finset.univ) => ht_nonneg_of_number_field (z c)
    positivity
  by_cases h0 : MvPolynomial.aeval z Q = 0
  · rw [h0, height_zero]; exact hpos
  have key := has_equivariant_lift.number_field_multivariate_estimate_2 F 1 b κ (fun _ _ => Q) (fun _ _ => hQ) z
    (fun _ => (MvPolynomial.aeval z Q)⁻¹) (by simp [Matrix.det_unique, h0])
    (fun l => by fin_cases l; simp [h0])
  calc ht (MvPolynomial.aeval z Q) = ht ((MvPolynomial.aeval z Q)⁻¹) := (height_axioms_inv _).symm
    _ ≤ dedekind_domain_field_condition_2.tuple_height_1 (fun _ : Fin 1 => (MvPolynomial.aeval z Q)⁻¹) :=
        coordinate_height_le_vector_height (fun _ : Fin 1 => (MvPolynomial.aeval z Q)⁻¹) 0
    _ ≤ _ := by simpa only [ht] using key

end number_field_zeta_condition


section linear_system_solution_quot_size_bound
variable {F : Type} [Field F] [NumberField F]

theorem zero_and_one_bounded {κ : Type} (b : ℕ) :
    Bounded_1 b (0 : MvPolynomial κ ℤ) ∧ Bounded_1 b (1 : MvPolynomial κ ℤ) := by
  obtain ⟨-, h0, -, hC, -⟩ := bombieri_lang_height_conjecture_holds_1 κ κ b b 0 0
  refine ⟨h0, ?_⟩
  have := hC 1 (by simp [Nat.one_le_two_pow])
  simpa using this

theorem bounded_polynomial_kernel {κ ι ρ : Type} [Fintype κ] [Fintype ι] [Finite ρ]
    {b : ℕ} (A : ρ → ι → MvPolynomial κ ℤ) (hA : ∀ l i, Bounded_1 b (A l i)) (z : κ → F)
    (v : ι → F) (i₀ : ι) (hv₀ : v i₀ = 1)
    (wed_100 : ∀ l, ∑ i, MvPolynomial.aeval z (A l i) * v i = 0)
    (huniq : ∀ x : ι → F, (∀ l, ∑ i, MvPolynomial.aeval z (A l i) * x i = 0) → x i₀ = 0 → x = 0)
    (i : ι) :
    ht (v i) ≤ has_equivariant_lift.arithmetic_size_bound (Fintype.card ι) b * (∑ c, ht (z c) + 1) := by
  classical
  set N := Fintype.card ι with h_loc_22791
  let e : ι ≃ Fin N := Fintype.equivFin ι
  let A' : Option ρ → ι → MvPolynomial κ ℤ := fun l i =>
    l.elim (if i = i₀ then 1 else 0) (fun l => A l i)
  have hA' : ∀ l i, Bounded_1 b (A' l i) := by
    intro l i
    cases l with
    | none =>
      simp only [A', Option.elim_none]
      split_ifs
      exacts [(zero_and_one_bounded b).2, (zero_and_one_bounded b).1]
    | some l => exact hA l i
  let M : Matrix (Option ρ) ι F := fun l i => MvPolynomial.aeval z (A' l i)
  have h_loc_9062 : ∀ x : ι → F, (Matrix.mulVec M x) none = x i₀ := by
    intro x; simp [M, A', Matrix.mulVec, dotProduct]
  have h_loc_13691 : ∀ (x : ι → F) l,
      (Matrix.mulVec M x) (some l) = ∑ i, MvPolynomial.aeval z (A l i) * x i := by
    intro x l; simp [M, A', Matrix.mulVec, dotProduct]
  have hinj : Function.Injective M.mulVecLin := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro x hx
    have hx' : ∀ l, (Matrix.mulVec M x) l = 0 := fun l => congrFun hx l
    exact huniq x (fun l => (h_loc_13691 x l).symm.trans (hx' (some l)))
      ((h_loc_9062 x).symm.trans (hx' none))
  have hlo_136 : Submodule.span F (Set.range M) = ⊤ := by
    apply Submodule.eq_top_of_finrank_eq
    have h1 := Matrix.rank_eq_finrank_span_row M
    rw [Matrix.rank, LinearMap.finrank_range_of_inj hinj] at h1
    exact h1.symm
  obtain ⟨s, h_mem_1607, hsspan, h_loc_23603⟩ := exists_linearIndependent F (Set.range M)
  let B := Basis.mk h_loc_23603 (by rw [Subtype.range_coe, hsspan, hlo_136])
  have : Fintype s := ((Set.finite_range M).subset h_mem_1607).fintype
  have hcard : Fintype.card s = N := by
    rw [← Module.finrank_eq_card_basis B, Module.finrank_fintype_fun_eq_card]
  let antilinear_part_eq : Fin N ≃ s := (Fintype.equivFinOfCardEq hcard).symm
  let complexity_select_option : Fin N → Option ρ := fun j => (h_mem_1607 (antilinear_part_eq j).2).choose
  have aeval_factorization : ∀ j, M (complexity_select_option j) = antilinear_part_eq j := fun j => (h_mem_1607 (antilinear_part_eq j).2).choose_spec
  have hrows : LinearIndependent F (fun j => M (complexity_select_option j)) := by
    have := h_loc_23603.comp antilinear_part_eq antilinear_part_eq.injective
    convert this using 1
    ext j : 1
    simp [aeval_factorization]
  have h_inj_120 : Function.Injective complexity_select_option := fun j j' h =>
    antilinear_part_eq.injective (Subtype.ext (by rw [← aeval_factorization, ← aeval_factorization, h]))
  let M' : Matrix (Fin N) (Fin N) F := fun j i => M (complexity_select_option j) (e.symm i)
  have h_linIndep_30 : LinearIndependent F (fun j => M' j) := by
    have := hrows.map' (LinearEquiv.funCongrLeft F F e.symm).toLinearMap (LinearEquiv.ker _)
    convert this using 1
    ext j i
    rfl
  have hdet' : M'.det ≠ 0 :=
    ((Matrix.isUnit_iff_isUnit_det _).mp
      (Matrix.linearIndependent_rows_iff_isUnit.mp h_linIndep_30)).ne_zero
  have hsum : ∀ q, ∑ i : Fin N, MvPolynomial.aeval z (A' q (e.symm i)) * v (e.symm i) =
      ∑ i, MvPolynomial.aeval z (A' q i) * v i := fun q =>
    Equiv.sum_comp e.symm (fun i => MvPolynomial.aeval z (A' q i) * v i)
  obtain ⟨p, hp⟩ : ∃ p, complexity_select_option p = none := by
    by_contra eva_108
    push Not at eva_108
    apply hdet'
    rw [← Matrix.exists_mulVec_eq_zero_iff]
    refine ⟨fun i => v (e.symm i), fun h0 => ?_, ?_⟩
    · have := congrFun h0 (e i₀)
      simp [hv₀] at this
    · ext j
      obtain ⟨l, hl⟩ := Option.ne_none_iff_exists'.mp (eva_108 j)
      simp only [Matrix.mulVec, dotProduct, M', M, Pi.zero_apply]
      rw [hsum, hl]
      exact wed_100 l
  have hN : 0 < N := Fintype.card_pos_iff.mpr ⟨i₀⟩
  let o : Fin N := ⟨0, hN⟩
  let σ := Equiv.swap o p
  let Pm : Fin N → Fin N → MvPolynomial κ ℤ := fun l i => A' (complexity_select_option (σ l)) (e.symm i)
  let t : Fin N → F := fun i => v (e.symm i)
  have dif_105 : (Matrix.of fun l i => MvPolynomial.aeval z (Pm l i)).det ≠ 0 := by
    have : (Matrix.of fun l i => MvPolynomial.aeval z (Pm l i)) = M'.submatrix σ id := by
      ext l i; rfl
    rw [this, Matrix.det_permute]
    refine mul_ne_zero ?_ hdet'
    rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
  have heq : ∀ l, ∑ i, MvPolynomial.aeval z (Pm l i) * t i = if (l : ℕ) = 0 then 1 else 0 := by
    intro l
    simp only [Pm, t]
    rw [hsum]
    by_cases hl : (l : ℕ) = 0
    · have hlo : l = o := Fin.ext hl
      simp only [hl, ite_true]
      rw [hlo, show σ o = p from Equiv.swap_apply_left o p, hp]
      simp [A', hv₀]
    · simp only [hl, ite_false]
      have hσ : σ l ≠ p := by
        intro h
        apply hl
        have : l = o := σ.injective (h.trans (Equiv.swap_apply_left o p).symm)
        rw [this]
      obtain ⟨l', hl'⟩ := Option.ne_none_iff_exists'.mp fun h => hσ (h_inj_120 (h.trans hp.symm))
      rw [hl']
      exact wed_100 l'
  have key := has_equivariant_lift.number_field_multivariate_estimate_2 F N b κ Pm (fun _ _ => hA' _ _) z t dif_105 heq
  calc ht (v i) = ht (t (e i)) := by simp [t]
    _ ≤ dedekind_domain_field_condition_2.tuple_height_1 t := coordinate_height_le_vector_height  t (e i)
    _ ≤ _ := by simpa only [ht] using key

end linear_system_solution_quot_size_bound

section CommonModulusApproximation_1
variable {σ : Type}

theorem effective_form_bound_mono {g g' : ℕ} {P : MvPolynomial σ ℤ} (h : g ≤ g') (hP : Bounded_1 g P) :
    Bounded_1 g' P :=
  (bombieri_lang_height_conjecture_holds_1 σ σ g g' P P).1 h hP

theorem bounded_zero_1 (g : ℕ) : Bounded_1 g (0 : MvPolynomial σ ℤ) :=
  (bombieri_lang_height_conjecture_holds_1 σ σ g g 0 0).2.1

theorem degree_coeff_bound_variable (i : σ) : Bounded_1 1 (MvPolynomial.X i : MvPolynomial σ ℤ) :=
  (bombieri_lang_height_conjecture_holds_1 σ σ 0 0 0 0).2.2.1 i

theorem bounded_int_const {g : ℕ} (m : ℤ) (h : m.natAbs ≤ 2 ^ g) :
    Bounded_1 g (MvPolynomial.C m : MvPolynomial σ ℤ) :=
  (bombieri_lang_height_conjecture_holds_1 σ σ g g 0 0).2.2.2.1 m h

theorem bounded_neg {g : ℕ} {P : MvPolynomial σ ℤ} (hP : Bounded_1 g P) : Bounded_1 g (-P) :=
  (bombieri_lang_height_conjecture_holds_1 σ σ g g P P).2.2.2.2.1 hP

theorem mv_polynomial_mul_bounded_add {g g' : ℕ} {P Q : MvPolynomial σ ℤ} (hP : Bounded_1 g P) (hQ : Bounded_1 g' Q) :
    Bounded_1 (g + g') (P * Q) :=
  (bombieri_lang_height_conjecture_holds_1 σ σ g g' P Q).2.2.2.2.2.2.1 hP hQ

theorem bounded_pow_1 {g : ℕ} {P : MvPolynomial σ ℤ} (hP : Bounded_1 g P) (k : ℕ) :
    Bounded_1 (k * g) (P ^ k) :=
  (bombieri_lang_height_conjecture_holds_1 σ σ g g P P).2.2.2.2.2.2.2.1 hP k

theorem bounded_sum_of_card_le_pow_two {τ : Type} {g : ℕ} (s : Finset τ) (f : τ → MvPolynomial σ ℤ)
    (h : ∀ i ∈ s, Bounded_1 g (f i)) : Bounded_1 (g + s.card) (∑ i ∈ s, f i) :=
  ((bombieri_lang_height_conjecture_holds_1 σ τ g g 0 0).2.2.2.2.2.2.2.2.2.2.2.2.1 s f h).1

theorem bounded_det_2 {τ : Type} [Fintype τ] [DecidableEq τ] {g : ℕ}
    (M : Matrix τ τ (MvPolynomial σ ℤ)) (h : ∀ i j, Bounded_1 g (M i j)) :
    Bounded_1 (Fintype.card τ * (g + Fintype.card τ)) M.det :=
  (bombieri_lang_height_conjecture_holds_1 σ τ g g 0 0).2.2.2.2.2.2.2.2.2.2.2.2.2.1 M h

theorem bounded_option_coeff_1 {g : ℕ} (R : MvPolynomial (Option σ) ℤ) (h : Bounded_1 g R)
    (k : ℕ) :
    Bounded_1 g ((MvPolynomial.optionEquivLeft ℤ σ R).coeff k) :=
  ((bombieri_lang_height_conjecture_holds_1 σ σ g g 0 0).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 R h).2 k

end CommonModulusApproximation_1

section h_arg_13805
variable {F : Type} [Field F]

def polynomial_of_bounded_coefficients {m : ℕ} (c : Fin m → F) : F[X] := ∑ a : Fin m, C (c a) * X ^ (a : ℕ)

theorem polynomial_of_coefficients_eq {m : ℕ} (c : Fin m → F) (j : ℕ) :
    (polynomial_of_bounded_coefficients c).coeff j = if h : j < m then c ⟨j, h⟩ else 0 := by
  simp only [polynomial_of_bounded_coefficients, finsetSum_coeff, coeff_C_mul_X_pow]
  split_ifs with h
  · rw [Finset.sum_eq_single ⟨j, h⟩ (fun b _ hb => by
      simp only [ite_eq_right_iff]; intro hj; exact absurd (Fin.ext hj.symm) hb) (by simp)]
    simp
  · exact Finset.sum_eq_zero fun b _ => by
      have := b.isLt; simp only [ite_eq_right_iff]; intro hj; omega

theorem nat_degree_of_coefficients_le {m : ℕ} (c : Fin m → F) : (polynomial_of_bounded_coefficients c).natDegree ≤ m - 1 :=
  natDegree_sum_le_of_forall_le _ _ fun a _ =>
    (natDegree_C_mul_X_pow_le _ _).trans (by have := a.isLt; omega)

theorem polynomial_of_coeffs_eq_self (p : F[X]) {m : ℕ} (h : p = 0 ∨ p.natDegree < m) :
    polynomial_of_bounded_coefficients (fun a : Fin m => p.coeff a) = p := by
  ext j
  rw [polynomial_of_coefficients_eq]
  split_ifs with hj
  · rfl
  · rcases h with rfl | h
    · simp
    · exact (coeff_eq_zero_of_natDegree_lt (by omega)).symm

theorem derivative_product_coeff_expansion {k m : ℕ} (Δ : F[X]) (x : Fin k → F) (y : Fin m → F) (l : ℕ) :
    (polynomial_of_bounded_coefficients x * derivative Δ - polynomial_of_bounded_coefficients y * Δ).coeff l =
      ∑ a : Fin k, x a *
        (if (a : ℕ) ≤ l then Δ.coeff (l - a + 1) * (((l - a : ℕ) : F) + 1) else 0) -
      ∑ b : Fin m, y b * (if (b : ℕ) ≤ l then Δ.coeff (l - b) else 0) := by
  simp only [polynomial_of_bounded_coefficients, coeff_sub, Finset.sum_mul, finsetSum_coeff, mul_assoc, coeff_C_mul,
    coeff_X_pow_mul', coeff_derivative]

variable [NumberField F] [DecidableEq F] [CharZero F]

theorem arithmetic_size_bound_mono {n n' b b' : ℕ} (hn : n ≤ n') (hb : b ≤ b') :
    has_equivariant_lift.arithmetic_size_bound n b ≤ has_equivariant_lift.arithmetic_size_bound n' b' := by
  unfold has_equivariant_lift.arithmetic_size_bound
  have := Nat.mul_le_mul hn hb
  exact Nat.mul_le_mul (Nat.factorial_le (by omega)) (Nat.pow_le_pow_right (by norm_num) (by omega))

theorem arithmetic_size_estimate (Δ : F[X]) (hΔ : Δ ≠ 0) {D : ℕ} (hD : Δ.natDegree ≤ D) {B : ℝ}
    (hB : ∀ j, ht (Δ.coeff j) ≤ B) (j : ℕ) :
    ht ((radical Δ).coeff j) ≤
      has_equivariant_lift.arithmetic_size_bound (2 * D + 1) (2 * D + 1) * ((D + 1) * B + 1) := by
  set padic_field_derivation := Δ.natDegree with hD0
  set r := radical Δ with hr
  set k := r.natDegree with hk
  have h_ne_93 : k ≤ padic_field_derivation := natDegree_radical_le
  have hB0 : 0 ≤ B := (ht_nonneg_of_number_field _).trans (hB 0)
  obtain ⟨w, hw⟩ := divRadical_dvd_derivative Δ
  have hrs : r * derivative Δ = w * Δ := by
    rw [hw]
    conv_rhs => rw [← EuclideanDomain.radical_mul_divRadical (a := Δ)]
    ring
  have h_loc_16253 : w = 0 ∨ w.natDegree < k := by
    by_cases hw0 : w = 0
    · exact Or.inl hw0
    right
    have has_matrix_derivative_at_ratio : derivative Δ ≠ 0 := fun h => hw0 (by
      rw [h, mul_zero] at hrs
      exact (mul_eq_zero.mp hrs.symm).resolve_right hΔ)
    have hD1 : padic_field_derivation ≠ 0 := fun h => has_matrix_derivative_at_ratio (derivative_of_natDegree_zero h)
    have h1 : k + (derivative Δ).natDegree = w.natDegree + padic_field_derivation := by
      have := congrArg natDegree hrs
      rwa [natDegree_mul radical_ne_zero has_matrix_derivative_at_ratio, natDegree_mul hw0 hΔ] at this
    have h2 : (derivative Δ).natDegree ≤ padic_field_derivation - 1 := natDegree_derivative_le Δ
    omega
  let z : Fin (padic_field_derivation + 1) → F := fun c => Δ.coeff c
  let coordinate_field_const : ℕ → MvPolynomial (Fin (padic_field_derivation + 1)) ℤ := fun j =>
    if h : j ≤ padic_field_derivation then MvPolynomial.X ⟨j, by omega⟩ else 0
  have h_loc_21733 : ∀ j, MvPolynomial.aeval z (coordinate_field_const j) = Δ.coeff j := by
    intro j
    by_cases h : j ≤ padic_field_derivation
    · simp [coordinate_field_const, h, z]
    · simp only [coordinate_field_const, h, dite_false, map_zero]
      exact (coeff_eq_zero_of_natDegree_lt (by omega)).symm
  have h_loc_21750 : ∀ j, Bounded_1 1 (coordinate_field_const j) := by
    intro j
    by_cases h : j ≤ padic_field_derivation
    · simp only [coordinate_field_const, h, dite_true]; exact degree_coeff_bound_variable _
    · simp only [coordinate_field_const, h, dite_false]; exact bounded_zero_1 _
  let A : Fin (k + padic_field_derivation) → Fin (k + 1) ⊕ Fin k → MvPolynomial (Fin (padic_field_derivation + 1)) ℤ := fun l i =>
    Sum.elim (fun a : Fin (k + 1) => if (a : ℕ) ≤ l then
        coordinate_field_const (l - a + 1) * MvPolynomial.C (((l - a : ℕ) : ℤ) + 1) else 0)
      (fun b : Fin k => if (b : ℕ) ≤ l then -coordinate_field_const (l - b) else 0) i
  have h_loc_23078 : ∀ l i, Bounded_1 (k + padic_field_derivation + 1) (A l i) := by
    intro l i
    cases i with
    | inl a =>
      simp only [A, Sum.elim_inl]
      split_ifs with h
      · have habs : (((l - a : ℕ) : ℤ) + 1).natAbs ≤ 2 ^ (k + padic_field_derivation) := by
          have : (((l - a : ℕ) : ℤ) + 1).natAbs = l - a + 1 := by omega
          rw [this]
          exact (show (l : ℕ) - a + 1 ≤ k + padic_field_derivation by omega).trans Nat.lt_two_pow_self.le
        exact effective_form_bound_mono (by omega) (mv_polynomial_mul_bounded_add (h_loc_21750 _) (bounded_int_const _ habs))
      · exact bounded_zero_1 _
    | inr b =>
      simp only [A, Sum.elim_inr]
      split_ifs
      · exact effective_form_bound_mono (by omega) (bounded_neg (h_loc_21750 _))
      · exact bounded_zero_1 _
  have h_loc_8005 : ∀ (x : Fin (k + 1) ⊕ Fin k → F) (l : Fin (k + padic_field_derivation)),
      ∑ i, MvPolynomial.aeval z (A l i) * x i =
        (polynomial_of_bounded_coefficients (fun a => x (Sum.inl a)) * derivative Δ -
          polynomial_of_bounded_coefficients (fun b => x (Sum.inr b)) * Δ).coeff l := by
    intro x l
    rw [derivative_product_coeff_expansion, Fintype.sum_sum_type, sub_eq_add_neg, ← Finset.sum_neg_distrib]
    congr 1 <;> refine Finset.sum_congr rfl fun a _ => ?_
    · simp only [A, Sum.elim_inl]
      split_ifs
      · simp [h_loc_21733, mul_comm]
      · simp
    · simp only [A, Sum.elim_inr]
      split_ifs
      · simp [h_loc_21733, mul_comm]
      · simp
  have h_mem_816 : ∀ (x : Fin (k + 1) ⊕ Fin k → F) (l : ℕ), k + padic_field_derivation ≤ l →
      (polynomial_of_bounded_coefficients (fun a => x (Sum.inl a)) * derivative Δ -
          polynomial_of_bounded_coefficients (fun b => x (Sum.inr b)) * Δ).coeff l = 0 := by
    intro x l hl
    rw [derivative_product_coeff_expansion]
    rw [Finset.sum_eq_zero fun a _ => ?_, Finset.sum_eq_zero fun b _ => ?_, sub_zero]
    · have := b.isLt
      rw [coeff_eq_zero_of_natDegree_lt (by omega)]; simp
    · have := a.isLt
      rw [coeff_eq_zero_of_natDegree_lt (by omega)]; simp
  let i₀ : Fin (k + 1) ⊕ Fin k := Sum.inl (Fin.last k)
  let v : Fin (k + 1) ⊕ Fin k → F := Sum.elim (fun a => r.coeff a) (fun b => w.coeff b)
  have hv₀ : v i₀ = 1 := (radical_monic_1 Δ).coeff_natDegree
  have wed_100 : ∀ l, ∑ i, MvPolynomial.aeval z (A l i) * v i = 0 := by
    intro l
    rw [h_loc_8005]
    have e1 : polynomial_of_bounded_coefficients (fun a : Fin (k + 1) => v (Sum.inl a)) = r :=
      polynomial_of_coeffs_eq_self r (Or.inr (by omega))
    have e2 : polynomial_of_bounded_coefficients (fun b : Fin k => v (Sum.inr b)) = w := polynomial_of_coeffs_eq_self w h_loc_16253
    rw [e1, e2, hrs, sub_self, coeff_zero]
  have huniq : ∀ x : Fin (k + 1) ⊕ Fin k → F,
      (∀ l, ∑ i, MvPolynomial.aeval z (A l i) * x i = 0) → x i₀ = 0 → x = 0 := by
    intro x hx hx0
    have exists_mvpolynomial_of_bivariate : polynomial_of_bounded_coefficients (fun a => x (Sum.inl a)) * derivative Δ =
        polynomial_of_bounded_coefficients (fun b => x (Sum.inr b)) * Δ := by
      rw [← sub_eq_zero]
      ext l
      rw [coeff_zero]
      by_cases hl : l < k + padic_field_derivation
      · rw [show l = ((⟨l, hl⟩ : Fin (k + padic_field_derivation)) : ℕ) from rfl, ← h_loc_8005 x ⟨l, hl⟩]
        exact hx ⟨l, hl⟩
      · exact h_mem_816 x l (by omega)
    have hdvd := radical_dvd_of_derivative_relation Δ _ _ exists_mvpolynomial_of_bivariate
    have hr0 : polynomial_of_bounded_coefficients (fun a => x (Sum.inl a)) = 0 := by
      by_contra eva_108
      have h1 : k ≤ (polynomial_of_bounded_coefficients (fun a => x (Sum.inl a))).natDegree := natDegree_le_of_dvd hdvd eva_108
      have h2 : (polynomial_of_bounded_coefficients (fun a => x (Sum.inl a))).natDegree ≤ k + 1 - 1 :=
        nat_degree_of_coefficients_le (fun a => x (Sum.inl a))
      have h3 : (polynomial_of_bounded_coefficients (fun a => x (Sum.inl a))).coeff k = 0 := by
        rw [polynomial_of_coefficients_eq]
        simp only [show k < k + 1 by omega, ↓reduceDIte]
        exact hx0
      have h4 : (polynomial_of_bounded_coefficients (fun a => x (Sum.inl a))).natDegree = k := by omega
      exact eva_108 (leadingCoeff_eq_zero.mp (by rw [leadingCoeff, h4, h3]))
    have tan_101 : polynomial_of_bounded_coefficients (fun b => x (Sum.inr b)) = 0 := by
      rw [hr0, zero_mul] at exists_mvpolynomial_of_bivariate
      exact (mul_eq_zero.mp exists_mvpolynomial_of_bivariate.symm).resolve_right hΔ
    funext i
    cases i with
    | inl a =>
      have := congrArg (fun p => p.coeff a) hr0
      simpa [polynomial_of_coefficients_eq, a.isLt] using this
    | inr b =>
      have := congrArg (fun p => p.coeff b) tan_101
      simpa [polynomial_of_coefficients_eq, b.isLt] using this
  have hsum : ∑ c, ht (z c) ≤ (D + 1) * B := by
    calc ∑ c, ht (z c) ≤ ∑ _c : Fin (padic_field_derivation + 1), B := Finset.sum_le_sum fun c _ => hB _
      _ = (padic_field_derivation + 1 : ℕ) * B := by simp
      _ ≤ (D + 1) * B := by gcongr; push_cast; exact_mod_cast (by omega : padic_field_derivation + 1 ≤ D + 1)
  have hC : has_equivariant_lift.arithmetic_size_bound (Fintype.card (Fin (k + 1) ⊕ Fin k)) (k + padic_field_derivation + 1) ≤
      has_equivariant_lift.arithmetic_size_bound (2 * D + 1) (2 * D + 1) := by
    rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_fin]
    exact arithmetic_size_bound_mono (by omega) (by omega)
  have hpos : 0 ≤ (has_equivariant_lift.arithmetic_size_bound (2 * D + 1) (2 * D + 1) : ℝ) * ((D + 1) * B + 1) := by
    positivity
  by_cases hj : j ≤ k
  · have key := bounded_polynomial_kernel A h_loc_23078 z v i₀ hv₀ wed_100 huniq (Sum.inl ⟨j, by omega⟩)
    calc ht (r.coeff j) = ht (v (Sum.inl ⟨j, by omega⟩)) := rfl
      _ ≤ _ := key
      _ ≤ _ := mul_le_mul (by exact_mod_cast hC) (by linarith [hsum])
          (by have := Finset.sum_nonneg fun c (_ : c ∈ Finset.univ) => ht_nonneg_of_number_field (z c); linarith)
          (by positivity)
  · rw [coeff_eq_zero_of_natDegree_lt (by omega), height_zero]
    exact hpos

end h_arg_13805

end Corollaries_1.Curves_1.NumberFieldMvPolynomial
