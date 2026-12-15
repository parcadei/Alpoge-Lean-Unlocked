module
public import P.MemBinaryPadicWeightFiltrationOfLe_M54820

@[expose] public section

noncomputable section

namespace w_arith.AbelianHeights_1

open Ari_102 Ari_102.Pri_101.PolynomialElimination_2 MvPolynomial w_arith

namespace MultivariatePolynomials_2

variable {ι : Type}

variable (p : ℕ) [Fact p.Prime]

variable [Fintype ι] [DecidableEq ι] (V : JacobianSystem ι)

theorem witt_truncation_kernel_mul {p : ℕ} [Fact p.Prime] {R : Type} [CommRing R]
    [CharP R p] {a b : ℕ} {x y : WittVector p R}
    (hx : x ∈ RingHom.ker (WittVector.truncate (p := p) (R := R) a))
    (hy : y ∈ RingHom.ker (WittVector.truncate (p := p) (R := R) b)) :
    x * y ∈ RingHom.ker (WittVector.truncate (p := p) (R := R) (a + b)) := by
  rw [WittVector.mem_ker_truncate] at hx hy ⊢
  rw [WittVector.eq_iterate_verschiebung hx, WittVector.eq_iterate_verschiebung hy,
    WittVector.iterate_verschiebung_mul]
  generalize (WittVector.frobenius^[b] (x.shift a) * WittVector.frobenius^[a] (y.shift b)) = z
  generalize a + b = n
  induction n with
  | zero => intro i hi; omega
  | succ n ih =>
    intro i hi
    rw [Function.iterate_succ_apply']
    cases i with
    | zero => exact WittVector.verschiebung_coeff_zero _
    | succ i => rw [WittVector.verschiebung_coeff_succ]; exact ih i (by omega)

omit [Fintype ι] [DecidableEq ι] in
theorem truncate_aeval_congr {p : ℕ} [Fact p.Prime] {R : Type} [CommRing R] {m : ℕ}
    {y x : ι → WittVector p R}
    (h : ∀ l, WittVector.truncate m (y l) = WittVector.truncate m (x l))
    (G : MvPolynomial ι ℤ) :
    WittVector.truncate m (aeval y G) = WittVector.truncate m (aeval x G) := by
  induction G using MvPolynomial.induction_on with
  | C a => simp
  | add f g hf hg => rw [map_add, map_add, map_add, map_add, hf, hg]
  | mul_X f l hf => rw [map_mul, map_mul, map_mul, map_mul, hf, aeval_X, aeval_X, h]

theorem aeval_taylor_remainder_mem_ideal_square {R : Type} [CommRing R] (J : Ideal R) (y h : ι → R)
    (hh : ∀ l, h l ∈ J) (G : MvPolynomial ι ℤ) :
    aeval (y + h) G - aeval y G - ∑ j, aeval y (pderiv j G) * h j ∈ J * J := by
  induction G using MvPolynomial.induction_on with
  | C a => simp
  | add f g hf hg =>
    have e : aeval (y + h) (f + g) - aeval y (f + g) - ∑ j, aeval y (pderiv j (f + g)) * h j =
        (aeval (y + h) f - aeval y f - ∑ j, aeval y (pderiv j f) * h j) +
        (aeval (y + h) g - aeval y g - ∑ j, aeval y (pderiv j g) * h j) := by
      simp only [map_add, add_mul, Finset.sum_add_distrib]; ring
    rw [e]; exact (J * J).add_mem hf hg
  | mul_X f l hf =>
    have hd : ∑ j, aeval y (pderiv j f) * h j ∈ J :=
      J.sum_mem fun j _ => J.mul_mem_left _ (hh j)
    have h1 : aeval (y + h) f - aeval y f ∈ J := by
      have := Ideal.mul_le_right hf
      have e : aeval (y + h) f - aeval y f =
          (aeval (y + h) f - aeval y f - ∑ j, aeval y (pderiv j f) * h j) +
            ∑ j, aeval y (pderiv j f) * h j := by ring
      rw [e]; exact J.add_mem this hd
    have hs : ∑ j, aeval y (pderiv j (f * X l)) * h j =
        (∑ j, aeval y (pderiv j f) * h j) * y l + aeval y f * h l := by
      have hX : ∀ j, aeval y (pderiv j (X l : MvPolynomial ι ℤ)) = if l = j then 1 else 0 := by
        intro j
        rw [pderiv_X]
        by_cases hj : l = j
        · subst hj; simp
        · simp [hj]
      calc ∑ j, aeval y (pderiv j (f * X l)) * h j
          = ∑ j, (aeval y (pderiv j f) * h j * y l + if l = j then aeval y f * h j else 0) := by
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul, map_add, map_mul, map_mul, hX j,
              aeval_X]
            split_ifs <;> ring
        _ = _ := by rw [Finset.sum_add_distrib, ← Finset.sum_mul, Finset.sum_ite_eq]; simp
    rw [hs]
    have e : aeval (y + h) (f * X l) - aeval y (f * X l) -
        ((∑ j, aeval y (pderiv j f) * h j) * y l + aeval y f * h l) =
        (aeval (y + h) f - aeval y f - ∑ j, aeval y (pderiv j f) * h j) * y l +
          (aeval (y + h) f - aeval y f) * h l := by
      simp only [map_mul, aeval_X, Pi.add_apply]; ring
    rw [e]
    exact (J * J).add_mem ((J * J).mul_mem_right _ hf) (Ideal.mul_mem_mul h1 (hh l))

theorem matrix_vanishing_criterion (S : Type) [Field S] [CharP S p] (n : ℕ) (hn : 1 ≤ n)
    (y : WittCoordinateLift p ι S)
    (hy : ∀ i, aeval y (V.eqn i) ∈ RingHom.ker (WittVector.truncate (p := p) (R := S) n))
    (hΔ : IsUnit (aeval y V.Δ)) :
    ∃ h : WittCoordinateLift p ι S, (∀ l, h l ∈ RingHom.ker (WittVector.truncate (p := p) (R := S) n)) ∧
      ∀ i, aeval (y + h) (V.eqn i) ∈
        RingHom.ker (WittVector.truncate (p := p) (R := S) (n + 1)) := by
  set J := RingHom.ker (WittVector.truncate (p := p) (R := S) n)
  set M : Matrix V.dependent V.dependent (WittVector p S) :=
    Matrix.of fun i j => aeval y (pderiv (j : ι) (V.eqn i)) with h_arg_5284
  have hM : IsUnit M.det := by
    obtain ⟨c, hc⟩ := V.mul_right_compatibility
    have e : aeval y (Matrix.of fun i j : V.dependent => pderiv (j : ι) (V.eqn i)).det =
        M.det := by
      rw [show (aeval y : MvPolynomial ι ℤ →ₐ[ℤ] WittVector p S)
          (Matrix.of fun i j : V.dependent => pderiv (j : ι) (V.eqn i)).det =
          ((aeval y : MvPolynomial ι ℤ →ₐ[ℤ] WittVector p S) : MvPolynomial ι ℤ →+*
            WittVector p S) (Matrix.of fun i j : V.dependent => pderiv (j : ι) (V.eqn i)).det
          from rfl, RingHom.map_det]
      rfl
    exact isUnit_of_dvd_unit ⟨aeval y c, by rw [← e, ← map_mul, ← hc]⟩ hΔ
  set e : V.dependent → WittVector p S := fun i => aeval y (V.eqn i) with he
  set v : V.dependent → WittVector p S := -(Matrix.mulVec M⁻¹ e) with wed_100
  have h_le_771 : ∀ j, v j ∈ J := by
    intro j
    simp only [wed_100, Pi.neg_apply, Matrix.mulVec, dotProduct]
    exact J.neg_mem (J.sum_mem fun k _ => J.mul_mem_left _ (hy k))
  set d : WittCoordinateLift p ι S := fun l => if hl : l ∈ V.dependent then v ⟨l, hl⟩ else 0 with hd
  have h_loc_5449 : ∀ l, d l ∈ J := by
    intro l
    by_cases hl : l ∈ V.dependent
    · simp only [hd, hl, dite_eq_left]; exact h_le_771 _
    · simp only [hd, hl, dite_eq_right, not_false_eq_true]; exact J.zero_mem
  refine ⟨d, h_loc_5449, fun i => ?_⟩
  have hT := aeval_taylor_remainder_mem_ideal_square J y d h_loc_5449 (V.eqn i)
  have coefficient_linear_map_3 : ∑ j, aeval y (pderiv j (V.eqn i)) * d j = -e i := by
    have h_loc_24619 : (Matrix.mulVec M v) i = -e i := by
      rw [wed_100, Matrix.mulVec_neg, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hM,
        Matrix.one_mulVec]
      rfl
    rw [← h_loc_24619]
    simp only [Matrix.mulVec, dotProduct, h_arg_5284, Matrix.of_apply]
    calc ∑ j, aeval y (pderiv j (V.eqn i)) * d j
        = ∑ j ∈ V.dependent, aeval y (pderiv j (V.eqn i)) * d j :=
          (Finset.sum_subset (Finset.subset_univ _) fun j _ hj => by
            simp only [hd, hj, dite_eq_right, not_false_eq_true, mul_zero]).symm
      _ = ∑ j : V.dependent, aeval y (pderiv (j : ι) (V.eqn i)) * d j :=
          (Finset.sum_coe_sort V.dependent _).symm
      _ = _ := Finset.sum_congr rfl fun j _ => by simp only [hd, j.2, dite_eq_left, Subtype.coe_eta]
  rw [coefficient_linear_map_3] at hT
  have hsq : J * J ≤ RingHom.ker (WittVector.truncate (p := p) (R := S) (n + 1)) := by
    refine Ideal.mul_le.2 fun a ha b hb => ?_
    have := witt_truncation_kernel_mul ha hb
    rw [WittVector.mem_ker_truncate] at this ⊢
    intro k hk; exact this k (by omega)
  have e2 : aeval (y + d) (V.eqn i) = aeval (y + d) (V.eqn i) - aeval y (V.eqn i) - -e i := by
    simp only [he]; ring
  rw [e2]
  exact hsq hT

theorem exists_witt_coordinate_lift (S : Type) [Field S] [Algebra (PrimeLocalAnalysis.padic_matrix_set_transform p) S]
    (x : WittCoordinateLift p ι S) (h0 : ∀ i, (aeval x (V.eqn i)).coeff 0 = 0)
    (h1 : ∀ i, (aeval x (V.eqn i)).coeff 1 = 0) (hΔ : IsUnit ((aeval x V.Δ).coeff 0)) :
    ∃ y : WittCoordinateLift p ι S, V.DifferentialGenericPoint y ∧
      ∀ l, (y l).coeff 0 = (x l).coeff 0 ∧ (y l).coeff 1 = (x l).coeff 1 := by
  have : CharP S p := charP_of_injective_algebraMap (algebraMap (PrimeLocalAnalysis.padic_matrix_set_transform p) S).injective p
  let good : ℕ → WittCoordinateLift p ι S → Prop := fun n y =>
    (∀ i, aeval y (V.eqn i) ∈ RingHom.ker (WittVector.truncate (p := p) (R := S) n)) ∧
      ∀ l, WittVector.truncate 2 (y l) = WittVector.truncate 2 (x l)
  have abs_val_eq_one_of_valuation_eq_one : ∀ y : WittCoordinateLift p ι S, (∀ l, WittVector.truncate 2 (y l) = WittVector.truncate 2 (x l)) →
      IsUnit (aeval y V.Δ) := by
    intro y hy
    refine WittVector.isUnit_of_coeff_zero_ne_zero _ ?_
    have := congrArg (fun w => w.coeff (0 : Fin 2)) (truncate_aeval_congr hy V.Δ)
    simp only [WittVector.coeff_truncate] at this
    rw [show ((0 : Fin 2) : ℕ) = 0 from rfl] at this
    rw [this]; exact hΔ.ne_zero
  have step : ∀ k (y : WittCoordinateLift p ι S), good (k + 2) y → ∃ y' : WittCoordinateLift p ι S, good (k + 3) y' ∧
      ∀ l, WittVector.truncate (k + 2) (y' l) = WittVector.truncate (k + 2) (y l) := by
    intro k y hy
    obtain ⟨h, hh, hnew⟩ := matrix_vanishing_criterion p V S (k + 2) (by omega) y hy.1 (abs_val_eq_one_of_valuation_eq_one y hy.2)
    have h_le_267 : ∀ m ≤ k + 2, ∀ l, WittVector.truncate m ((y + h) l) =
        WittVector.truncate m (y l) := by
      intro m hm l
      have hz : WittVector.truncate m (h l) = 0 := by
        have := hh l
        rw [WittVector.mem_ker_truncate] at this
        exact (RingHom.mem_ker).1
          ((WittVector.mem_ker_truncate _ _).2 fun i hi => this i (by omega))
      rw [Pi.add_apply, map_add, hz, add_zero]
    refine ⟨y + h, ⟨hnew, fun l => ?_⟩, h_le_267 (k + 2) le_rfl⟩
    rw [h_le_267 2 (by omega), hy.2 l]
  choose! f hf h_inj_122 using step
  let sq : ℕ → WittCoordinateLift p ι S := fun k => Nat.rec x (fun k y => f k y) k
  have h_loc_9712 : ∀ k, sq (k + 1) = f k (sq k) := fun k => rfl
  have prime_power_window_sq : ∀ k, good (k + 2) (sq k) := by
    intro k
    induction k with
    | zero =>
      refine ⟨fun i => (WittVector.mem_ker_truncate _ _).2 fun j hj => ?_, fun l => rfl⟩
      interval_cases j
      · exact h0 i
      · exact h1 i
    | succ k ih => rw [h_loc_9712]; exact hf k _ ih
  have h_le_6632 : ∀ j k, j ≤ k → ∀ l, (sq k l).coeff j = (sq j l).coeff j := by
    intro j k hjk l
    induction k, hjk using Nat.le_induction with
    | base => rfl
    | succ k hjk ih =>
      rw [← ih, h_loc_9712]
      have := congrArg (fun w => w.coeff (⟨j, by omega⟩ : Fin (k + 2))) (h_inj_122 k (sq k) (prime_power_window_sq k) l)
      simpa only [WittVector.coeff_truncate] using this
  let z : WittCoordinateLift p ι S := fun l => WittVector.mk p fun j => (sq j l).coeff j
  have h_loc_1156 : ∀ N l,
      WittVector.truncate (N + 1) (z l) = WittVector.truncate (N + 1) (sq N l) := by
    intro N l
    ext i
    simp only [WittVector.coeff_truncate, z, WittVector.coeff_mk]
    exact (h_le_6632 i N (by omega) l).symm
  have h_loc_21709 : ∀ l, WittVector.truncate 2 (z l) = WittVector.truncate 2 (x l) := by
    intro l
    rw [h_loc_1156 1 l]
    ext i
    simp only [WittVector.coeff_truncate]
    have := congrArg (fun w => w.coeff (⟨i, by omega⟩ : Fin 2)) ((prime_power_window_sq 1).2 l)
    simpa only [WittVector.coeff_truncate] using this
  refine ⟨z, ⟨fun i => ?_, ?_⟩, fun l => ?_⟩
  · ext N
    have h_loc_21736 := congrArg (fun w => w.coeff (⟨N, by omega⟩ : Fin (N + 1)))
      (truncate_aeval_congr (h_loc_1156 N) (V.eqn i))
    simp only [WittVector.coeff_truncate] at h_loc_21736
    rw [h_loc_21736, WittVector.zero_coeff]
    exact ((WittVector.mem_ker_truncate _ _).1 ((prime_power_window_sq N).1 i)) N (by omega)
  · have := congrArg (fun w => w.coeff (0 : Fin 2)) (truncate_aeval_congr h_loc_21709 V.Δ)
    simp only [WittVector.coeff_truncate] at this
    rw [show ((0 : Fin 2) : ℕ) = 0 from rfl] at this
    rw [this]; exact hΔ
  · have e0 := congrArg (fun w => w.coeff (0 : Fin 2)) (h_loc_21709 l)
    have e1 := congrArg (fun w => w.coeff (1 : Fin 2)) (h_loc_21709 l)
    simp only [WittVector.coeff_truncate] at e0 e1
    exact ⟨e0, e1⟩

omit [Fintype ι] [DecidableEq ι] in
theorem map_aeval_int_3 {A B σ : Type} [CommRing A] [CommRing B] (φ : A →+* B)
    (g : σ → A) (G : MvPolynomial σ ℤ) : φ (aeval g G) = aeval (fun i => φ (g i)) G := by
  rw [MvPolynomial.map_aeval, Subsingleton.elim (φ.comp (algebraMap ℤ A)) (algebraMap ℤ B)]
  rfl

omit [Fintype ι] [DecidableEq ι] in
theorem witt_support_polynomial_eval {S : Type} [CommRing S] [Algebra (PrimeLocalAnalysis.padic_matrix_set_transform p) S]
    (y : WittCoordinateLift p ι S) (l : ι) (n : ℕ) (hn : n < 2) :
    (WittVector.map (ev (PrimeLocalAnalysis.padic_matrix_set_transform p) (fun _ : ι => 2) y).toRingHom
      (exists_universal_support_polynomial p (fun _ : ι => 2) (PrimeLocalAnalysis.padic_matrix_set_transform p) l)).coeff n = (y l).coeff n := by
  rw [WittVector.map_coeff]
  simp only [exists_universal_support_polynomial, WittVector.coeff_mk, hn, ↓reduceDIte]
  exact MvPolynomial.aeval_X (R := PrimeLocalAnalysis.padic_matrix_set_transform p)
    (fun v : RelationTerm (fun _ : ι => 2) => (y v.1.1).coeff v.1.2) ⟨(l, n), hn⟩

omit [Fintype ι] [DecidableEq ι] in
theorem universal_quadratic_support {S : Type} [CommRing S] [Algebra (PrimeLocalAnalysis.padic_matrix_set_transform p) S]
    (y : WittCoordinateLift p ι S) (G : MvPolynomial ι ℤ) (n : ℕ) (hn : n < 2) :
    ev (PrimeLocalAnalysis.padic_matrix_set_transform p) (fun _ : ι => 2) y
      ((aeval (exists_universal_support_polynomial p (fun _ : ι => 2) (PrimeLocalAnalysis.padic_matrix_set_transform p)) G).coeff n) = (aeval y G).coeff n := by
  have e1 : ev (PrimeLocalAnalysis.padic_matrix_set_transform p) (fun _ : ι => 2) y
      ((aeval (exists_universal_support_polynomial p (fun _ : ι => 2) (PrimeLocalAnalysis.padic_matrix_set_transform p)) G).coeff n) =
      (aeval (fun l => WittVector.map (ev (PrimeLocalAnalysis.padic_matrix_set_transform p) (fun _ : ι => 2) y).toRingHom
        (exists_universal_support_polynomial p (fun _ : ι => 2) (PrimeLocalAnalysis.padic_matrix_set_transform p) l)) G).coeff n := by
    rw [← map_aeval_int_3 (WittVector.map (ev (PrimeLocalAnalysis.padic_matrix_set_transform p) (fun _ : ι => 2) y).toRingHom),
      WittVector.map_coeff]
    rfl
  rw [e1, ← WittVector.coeff_truncate (n := 2) _ ⟨n, hn⟩,
    ← WittVector.coeff_truncate (n := 2) (aeval y G) ⟨n, hn⟩,
    map_aeval_int_3 (WittVector.truncate 2), map_aeval_int_3 (WittVector.truncate 2)]
  have e2 : (fun l => WittVector.truncate 2 (WittVector.map
      (ev (PrimeLocalAnalysis.padic_matrix_set_transform p) (fun _ : ι => 2) y).toRingHom
      (exists_universal_support_polynomial p (fun _ : ι => 2) (PrimeLocalAnalysis.padic_matrix_set_transform p) l))) = fun l => WittVector.truncate 2 (y l) := by
    funext l
    refine TruncatedWittVector.ext fun i => ?_
    rw [WittVector.coeff_truncate, WittVector.coeff_truncate]
    exact witt_support_polynomial_eval p y l i i.2
  rw [e2]

omit [Fintype ι] [DecidableEq ι] in
theorem eval_witt_var {S : Type} [CommRing S] [Algebra (PrimeLocalAnalysis.padic_matrix_set_transform p) S] (y : WittCoordinateLift p ι S)
    (v : RelationTerm (fun _ : ι => 2)) :
    ev (PrimeLocalAnalysis.padic_matrix_set_transform p) (fun _ : ι => 2) y (X v) = (y v.1.1).coeff v.1.2 :=
  MvPolynomial.aeval_X (R := PrimeLocalAnalysis.padic_matrix_set_transform p)
    (fun v : RelationTerm (fun _ : ι => 2) => (y v.1.1).coeff v.1.2) v

omit [Fintype ι] [DecidableEq ι] in
theorem witt_nested_polynomial_eval {S : Type} [CommRing S] [Algebra (PrimeLocalAnalysis.padic_matrix_set_transform p) S] (y : WittCoordinateLift p ι S)
    (Q : MvPolynomial ι (MvPolynomial ι (PrimeLocalAnalysis.padic_matrix_set_transform p))) :
    ev (PrimeLocalAnalysis.padic_matrix_set_transform p) (fun _ : ι => 2) y (nested_polynomial_hom _ Q) =
      eval (fun l => (y l).coeff 1) (map (aeval fun l => (y l).coeff 0).toRingHom Q) := by
  induction Q using MvPolynomial.induction_on with
  | C a =>
    rw [map_C, eval_C]
    simp only [nested_polynomial_hom, coe_eval₂Hom, eval₂_C]
    change ev (PrimeLocalAnalysis.padic_matrix_set_transform p) (fun _ : ι => 2) y (aeval (fun l => X (coordinate_relation_term_3 l)) a) =
      aeval (fun l => (y l).coeff 0) a
    rw [← AlgHom.comp_apply, MvPolynomial.comp_aeval]
    have e : (fun i => ev (PrimeLocalAnalysis.padic_matrix_set_transform p) (fun _ : ι => 2) y (X (coordinate_relation_term_3 i))) =
        fun l => (y l).coeff 0 := funext fun l => eval_witt_var p y _
    rw [e]
  | add f g hf hg => rw [map_add, map_add, map_add, eval_add, hf, hg]
  | mul_X f l hf =>
    rw [map_mul, map_mul, map_mul, eval_mul, hf, map_X, eval_X]
    simp only [nested_polynomial_hom, coe_eval₂Hom, eval₂_X]
    rw [eval_witt_var]
    rfl

theorem exists_linear_solution_preserving_free_coords {S : Type} [Field S] (a : V.dependent → ι → S)
    (c : V.dependent → S) (dif_105 : (Matrix.of fun i j : V.dependent => a i j).det ≠ 0)
    (t : ι → S) :
    ∃ u : ι → S, (∀ l ∉ V.dependent, u l = t l) ∧ ∀ i, ∑ j, a i j * u j + c i = 0 := by
  classical
  set M : Matrix V.dependent V.dependent S := Matrix.of fun i j : V.dependent => a i j
  set r : V.dependent → S := fun i =>
    -(c i + ∑ j ∈ Finset.univ.filter (· ∉ V.dependent), a i j * t j)
  set v := M⁻¹.mulVec r
  refine ⟨fun l => if h : l ∈ V.dependent then v ⟨l, h⟩ else t l, fun l hl => by simp [hl],
    fun i => ?_⟩
  have h_loc_24619 : M.mulVec v = r := by
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.2 dif_105),
      Matrix.one_mulVec]
  have hi := congrFun h_loc_24619 i
  simp only [Matrix.mulVec, dotProduct, M, Matrix.of_apply] at hi
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (· ∈ V.dependent)]
  have e1 : ∑ j ∈ Finset.univ.filter (· ∈ V.dependent),
      a i j * (if h : j ∈ V.dependent then v ⟨j, h⟩ else t j) = ∑ j : V.dependent, a i j * v j := by
    rw [Finset.filter_mem_eq_inter, Finset.univ_inter, ← Finset.sum_coe_sort V.dependent]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp [j.2]
  have e2 : ∑ j ∈ Finset.univ.filter (· ∉ V.dependent),
      a i j * (if h : j ∈ V.dependent then v ⟨j, h⟩ else t j) =
      ∑ j ∈ Finset.univ.filter (· ∉ V.dependent), a i j * t j := by
    refine Finset.sum_congr rfl fun j hj => ?_
    simp [(Finset.mem_filter.1 hj).2]
  rw [e1, e2, hi]
  simp only [r]
  ring

theorem vanishing_derivative_bound (A : Pol_101 (PrimeLocalAnalysis.padic_matrix_set_transform p) (fun _ : ι => 2))
    (hA : ∀ (S : Type) [Field S] [Algebra (PrimeLocalAnalysis.padic_matrix_set_transform p) S] (x : WittCoordinateLift p ι S), V.DifferentialGenericPoint x →
      ev (PrimeLocalAnalysis.padic_matrix_set_transform p) _ x A = 0) (k : ℕ)
    (Q : MvPolynomial ι (MvPolynomial ι (PrimeLocalAnalysis.padic_matrix_set_transform p)))
    (B : V.dependent → Pol_101 (PrimeLocalAnalysis.padic_matrix_set_transform p) (fun _ : ι => 2))
    (hQ : ∀ m ∈ Q.support, ∀ j ∈ V.dependent, m j = 0)
    (h : V.quadratic_polynomial_atlas p ^ k * A = nested_polynomial_hom _ Q + ∑ i, B i * (V.witt_constraint_polynomials p i).coeff 1) (m : ι →₀ ℕ)
    (S : Type) [Field S] [Algebra (PrimeLocalAnalysis.padic_matrix_set_transform p) S] (x : ι → S)
    (hx : ∀ i, aeval x (V.eqn i) = 0) (hΔ : aeval x V.Δ ≠ 0) : aeval x (Q.coeff m) = 0 := by
  classical
  have : CharP S p := charP_of_injective_algebraMap (algebraMap (PrimeLocalAnalysis.padic_matrix_set_transform p) S).injective p
  have : Infinite S := Infinite.of_injective _ (algebraMap (PrimeLocalAnalysis.padic_matrix_set_transform p) S).injective
  choose mem_adjoint_orbit_approximation_1 hpdeg h_loc_4213 using fun i => exists_dependent_partial_relation p V i
  set a : V.dependent → ι → S := fun i j => aeval (fun l => x l ^ p) (pderiv j (V.eqn i))
  set c : V.dependent → S := fun i => aeval x (mem_adjoint_orbit_approximation_1 i)
  have dif_105 : (Matrix.of fun i j : V.dependent => a i j).det ≠ 0 := by
    have e : (Matrix.of fun i j : V.dependent => a i j) =
        (aeval (fun l => x l ^ p) : MvPolynomial ι ℤ →ₐ[ℤ] S).toRingHom.mapMatrix
          (Matrix.of fun i j : V.dependent => pderiv (j : ι) (V.eqn i)) := by
      ext i j
      rfl
    rw [e, ← RingHom.map_det]
    intro h0
    have hd := map_dvd (aeval (fun l => x l ^ p) : MvPolynomial ι ℤ →ₐ[ℤ] S) V.mul_right_compatibility
    have hfr : aeval (fun l => x l ^ p) V.Δ = (aeval x V.Δ) ^ p := by
      rw [← frobenius_def, map_aeval_int_3]
      rfl
    change aeval (fun l => x l ^ p)
      (Matrix.of fun i j : V.dependent => pderiv (j : ι) (V.eqn i)).det = 0 at h0
    rw [h0, zero_dvd_iff, hfr] at hd
    exact hΔ (pow_eq_zero_iff (Fact.out : p.Prime).ne_zero |>.1 hd)
  set h_loc_10924 := map (aeval x : MvPolynomial ι (PrimeLocalAnalysis.padic_matrix_set_transform p) →ₐ[PrimeLocalAnalysis.padic_matrix_set_transform p] S).toRingHom Q
    with hQx
  have szp_100 : ∀ t : ι → S, eval t h_loc_10924 = 0 := by
    intro t
    obtain ⟨u, hu, hme_100⟩ := exists_linear_solution_preserving_free_coords V a c dif_105 t
    let z : WittCoordinateLift p ι S := fun l =>
      WittVector.mk p fun n => if n = 0 then x l else if n = 1 then u l else 0
    have h_loc_8439 : ∀ l, (z l).coeff 0 = x l := fun l => by simp [z]
    have coordinate_height_bound_one : ∀ l, (z l).coeff 1 = u l := fun l => by simp [z]
    have hc0 : ∀ G : MvPolynomial ι ℤ, (aeval z G).coeff 0 = aeval x G := by
      intro G
      have h' := map_aeval_int_3 (WittVector.constantCoeff (p := p) (R := S)) z G
      have e : (fun i => WittVector.constantCoeff (p := p) (R := S) (z i)) = x := funext h_loc_8439
      rw [e] at h'
      exact h'
    have h0 : ∀ i, (aeval z (V.eqn i)).coeff 0 = 0 := fun i => by rw [hc0, hx i]
    have h_loc_10125 : IsUnit ((aeval z V.Δ).coeff 0) := by rw [hc0]; exact isUnit_iff_ne_zero.2 hΔ
    have h1 : ∀ i, (aeval z (V.eqn i)).coeff 1 = 0 := by
      intro i
      rw [← universal_quadratic_support p z _ 1 (by norm_num)]
      change ev (PrimeLocalAnalysis.padic_matrix_set_transform p) (fun _ : ι => 2) z ((V.witt_constraint_polynomials p i).coeff 1) = 0
      rw [h_loc_4213 i, map_add, map_sum, ← hme_100 i]
      congr 1
      · refine Finset.sum_congr rfl fun j _ => ?_
        rw [map_mul, eval_witt_var]
        simp only [binary_relation_term_2, coordinate_height_bound_one]
        congr 1
        have lie_generators_eq_smul : (fun l => ev (PrimeLocalAnalysis.padic_matrix_set_transform p) (fun _ : ι => 2) z
            ((exists_universal_support_polynomial p (fun _ : ι => 2) (PrimeLocalAnalysis.padic_matrix_set_transform p) l).coeff 0 ^ p ^ ((fun _ : ι => 2) l - 1))) =
            fun l => x l ^ p := by
          funext l
          rw [map_pow]
          simp only [exists_universal_support_polynomial, WittVector.coeff_mk]
          rw [dite_eq_left_of_eq_true (eq_true (by norm_num : 0 < 2)),
            show p ^ (2 - 1) = p by norm_num]
          exact congrArg (· ^ p) ((eval_witt_var p z ⟨(l, 0), by norm_num⟩).trans (h_loc_8439 l))
        rw [disjoint_average_norm_dist_bounds, ← AlgHom.comp_apply, MvPolynomial.comp_aeval, lie_generators_eq_smul, ← algebraMap_int_eq,
          aeval_map_algebraMap]
      · have lie_generators_eq_smul : (fun l => ev (PrimeLocalAnalysis.padic_matrix_set_transform p) (fun _ : ι => 2) z (X (coordinate_relation_term_3 l))) = x :=
          funext fun l => (eval_witt_var p z _).trans (h_loc_8439 l)
        rw [quadratic_coordinate_map, ← AlgHom.comp_apply, MvPolynomial.comp_aeval, lie_generators_eq_smul]
    obtain ⟨y, hy, hyz⟩ := exists_witt_coordinate_lift p V S z h0 h1 h_loc_10125
    have exi_115 := congrArg (ev (PrimeLocalAnalysis.padic_matrix_set_transform p) (fun _ : ι => 2) y) h
    have hrel : ∀ i, ev (PrimeLocalAnalysis.padic_matrix_set_transform p) (fun _ : ι => 2) y ((V.witt_constraint_polynomials p i).coeff 1) = 0 :=
      fun i => by
        change ev (PrimeLocalAnalysis.padic_matrix_set_transform p) (fun _ : ι => 2) y
          ((aeval (exists_universal_support_polynomial p (fun _ : ι => 2) (PrimeLocalAnalysis.padic_matrix_set_transform p)) (V.eqn i)).coeff 1) = 0
        rw [universal_quadratic_support p y _ 1 (by norm_num), hy.1 i, WittVector.zero_coeff]
    rw [map_mul, hA S y hy, mul_zero, map_add, map_sum] at exi_115
    simp only [map_mul, hrel, mul_zero, Finset.sum_const_zero, add_zero] at exi_115
    rw [witt_nested_polynomial_eval] at exi_115
    have hy0 : (fun l => (y l).coeff 0) = x := funext fun l => (hyz l).1.trans (h_loc_8439 l)
    have hy1 : (fun l => (y l).coeff 1) = u := funext fun l => (hyz l).2.trans (coordinate_height_bound_one l)
    rw [hy0, hy1] at exi_115
    rw [eval, ← hQx] at exi_115
    rw [eval]
    refine (eval₂_congr (f := RingHom.id S) (p := h_loc_10924) t u ?_).trans exi_115.symm
    intro l n hl hn
    have h_le_2579 : n ∈ Q.support := by
      rw [mem_support_iff]
      intro h'
      apply hn
      rw [hQx, coeff_map, h', map_zero]
    have h_le_8600 : l ∉ V.dependent := fun hD => (Finsupp.mem_support_iff.1 hl) (hQ n h_le_2579 l hD)
    exact (hu l h_le_8600).symm
  have h_ne_zero_368 : h_loc_10924 = 0 := MvPolynomial.funext fun t => by rw [szp_100 t, map_zero]
  have := congrArg (fun q : MvPolynomial ι S => q.coeff m) h_ne_zero_368
  simp only [hQx, coeff_map] at this
  simpa using this

end MultivariatePolynomials_2

end w_arith.AbelianHeights_1
