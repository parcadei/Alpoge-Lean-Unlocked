import P.NormKroneckerEqMul_M86950
import P.EtaleSolutionProductRatio_M03567
import P.DifferentialGeneratingSystem_M67728
set_option autoImplicit false

namespace ValuedPolynomialAlgebra.LocalPolynomialBounds
open Matrix NumberField MvPolynomial ValuedFieldExtensions_6 E291425 ArithmeticPolynomials_5 Height Sum w_arith w_arith.V w_arith.V.EffectiveForm_1 w_arith.AllDegreesForm_1 w_arith.AllDegreesForm_1.height_bound_with_error
open Fintype (card)
open Module (finrank)
open AlgebraicCoordinates_1 (lie_hom_of_commutator commutator_map_smul commutator_height_pow_le number_field_finrank_pos)
noncomputable section
variable {F : Type} [Field F] [NumberField F]

theorem power_series_map_of_derivations {ι κ : Type} [Fintype ι] [Fintype κ] {a : ι → F} {b : κ → F} (ha : a ≠ 0) (hb : b ≠ 0) {N : ℕ} (hN : 0 < N)
    (hi : ∀ (v : InfinitePlace F) i, ∃ k, v (a i) ≤ N * v (b k)) (hf : ∀ (w : FinitePlace F) i, ∃ k, w (a i) ≤ w (b k)) :
    lie_hom_of_commutator a ≤ lie_hom_of_commutator b + 2 * Real.log N := by
  have f : ∀ w : FinitePlace F, ⨆ i, w (a i) ≤ w ((1 : F) ^ 0) * ⨆ i, w (b i) := fun w => by
    rw [pow_zero, map_one, one_mul]
    exact Real.iSup_le (fun i => (hf w i).elim fun k h => h.trans (le_ciSup (f := fun k => w (b k)) (Finite.bddAbove_range _) k))
      (Real.iSup_nonneg fun _ => apply_nonneg _ _)
  have := ranked_value_uniform_bound (B := Unit) (κ := Empty) ha hb (fun _ => 1) (fun _ => Empty.elim) (fun _ => ⟨one_ne_zero, (·.elim)⟩) 0
    (fun _ _ => by simp [pointwise_sum_mem]) 0 0 N hN (fun v => ⟨(), by
      rw [pow_zero, map_one, one_mul]
      exact Real.iSup_le (fun i => (hi v i).elim fun k h => h.trans (mul_le_mul_of_nonneg_left
        (le_ciSup (f := fun k => v (b k)) (Finite.bddAbove_range _) k) N.cast_nonneg))
        (mul_nonneg N.cast_nonneg (Real.iSup_nonneg fun _ => apply_nonneg _ _))⟩)
    (fun w => ⟨(), (mul_le_of_le_one_left (Real.iSup_nonneg fun _ => apply_nonneg _ _) (finite_place_nat_le_one w N)).trans (f w)⟩) ∅ ∅
    (fun _ h => absurd h (Finset.notMem_empty _)) fun w _ => ⟨(), (·.elim), f w⟩
  rw [lie_hom_of_commutator, lie_hom_of_commutator, div_add' _ _ _ (number_field_finrank_pos F).ne']
  refine div_le_div_of_nonneg_right ?_ (number_field_finrank_pos F).le
  simp only [Nat.cast_zero, zero_mul, add_zero] at this
  linarith
theorem product_invariant_eq_sum {α ι : Type} [Fintype α] [DecidableEq α] [Fintype ι] {x : α → ι → F} (h : ∀ a, x a ≠ 0) :
    lie_hom_of_commutator (fun I : α → ι => ∏ a, x a (I a)) = ∑ a, lie_hom_of_commutator (x a) := by
  simp only [lie_hom_of_commutator]
  rw [← Finset.sum_div, logHeight_fun_prod_eq (ι := fun _ => ι) h]
theorem det_pow_mul_prod_det_eq {R : Type} [CommRing R] {r m : ℕ} (C : Matrix (Fin m → Fin r) (Fin m → Fin r) R) (w : Fin m → Fin 2 × Fin r → Fin r → R) :
    (C.det ^ 2 ^ m) ^ (2 * r) * (∏ l, ∏ h : Fin 2, (of fun i => w l (h, i)).det) ^ (2 * r) ^ m =
      (∏ H : Fin m → Fin 2, (of fun I : Fin m → Fin r => C *ᵥ fun J => ∏ l, w l (H l, I l) (J l)).det) ^ (2 * r) := by
  have e : (∏ l, ∏ h : Fin 2, (of fun i => w l (h, i)).det) ^ (2 * r) ^ m =
      (∏ H : Fin m → Fin 2, (of fun I J : Fin m → Fin r => ∏ l, w l (H l, I l) (J l)).det) ^ (2 * r) := by
    rw [mul_pow, pow_mul, ← ValuedFieldExtensions_3.WeightlessPointMass.prod_binary_choices_sq, pow_right_comm, pow_mul', ← Finset.prod_pow, ← Finset.prod_pow _ r]
    exact congrArg (· ^ 2) (Finset.prod_congr rfl fun H _ => (ValuedFieldExtensions_3.WeightlessPointMass.kronecker_det_pow m fun l => of fun i => w l (H l, i)).symm)
  rw [e, ← mul_pow, show C.det ^ 2 ^ m = ∏ _H : Fin m → Fin 2, C.det by simp, ← Finset.prod_mul_distrib]
  refine congrArg (· ^ _) (Finset.prod_congr rfl fun H _ => ?_)
  rw [mul_comm, ← det_transpose C, ← det_mul]
  exact congrArg det (Matrix.ext fun I K => by simp [mul_apply, mulVec, dotProduct, mul_comm])
theorem evaluated_matrix_inverse {r m : ℕ} (hr : 0 < r) (C : Matrix (Fin m → Fin r) (Fin m → Fin r) F) (w : Fin m → Fin 2 × Fin r → Fin r → F)
    (π : Fin m → Equiv.Perm (Fin 2 × Fin r)) (Θ : ℝ) (hC : C.det ≠ 0) (hw : ∀ l h, (of fun i => w l (h, i)).det ≠ 0)
    (hΘ : ∀ i : Fin m → Fin 2 × Fin r, lie_hom_of_commutator (C *ᵥ fun J => ∏ l, w l (i l) (J l)) ≤ Θ) :
    ∑ l, lie_hom_of_commutator ![∏ h : Fin 2, (of fun i => w l (h, i)).det, ∏ h : Fin 2, (of fun i => w l (π l (h, i))).det] ≤ 2 * r * (Θ + m * r) := by
  have : Nonempty (Fin r) := ⟨⟨0, hr⟩⟩
  have h0 : ∀ l p, ∃ j, w l p j ≠ 0 := fun l p => not_forall.1 fun e => hw l p.1 (det_eq_zero_of_row_eq_zero p.2 e)
  choose j hj using h0
  obtain ⟨ρ, tendsto_inv_pow_at_top_zero, r1⟩ : ∃ ρ : Fin m → Fin 2 → Equiv.Perm (Fin 2 × Fin r), (∀ l, ρ l 0 = 1) ∧ ∀ l, ρ l 1 = π l :=
    ⟨fun l => ![1, π l], fun _ => rfl, fun _ => rfl⟩
  let d : Fin m → Fin 2 → F := fun l a => ∏ h : Fin 2, (of fun i => w l (ρ l a (h, i))).det
  have d0 : ∀ l, d l 0 ≠ 0 := fun l => Finset.prod_ne_zero_iff.2 fun h _ => by rw [tendsto_inv_pow_at_top_zero]; exact hw l h
  let b : (Fin m → Fin 2 × Fin r) → (Fin m → Fin r) → F := fun i => C *ᵥ fun J => ∏ l, w l (i l) (J l)
  have exi_122 : ∀ i, b i ≠ 0 := fun i e => Finset.prod_ne_zero_iff.2 (fun l _ => hj l (i l))
    (congrFun (eq_zero_of_mulVec_eq_zero hC e) fun l => j l (i l))
  choose k hk using fun i => Function.ne_iff.1 (exi_122 i)
  let e : (Fin m → Fin 2) → (Fin m → Fin 2) × (Fin m → Fin r) ≃ (Fin m → Fin 2 × Fin r) := fun A =>
    (Equiv.arrowProdEquivProdArrow (Fin m) (fun _ => Fin 2) fun _ => Fin r).symm.trans (Equiv.piCongrRight fun l => ρ l (A l))
  let z : (Fin m → Fin 2) → F := fun A => ∏ H, (of fun I => b (e A (H, I))).det
  have symmetric_shear_conjugation := pow_ne_zero (2 * r) (pow_ne_zero (2 ^ m) hC)
  have h3 : (C.det ^ 2 ^ m) ^ (2 * r) • (fun A : Fin m → Fin 2 => ∏ l, d l (A l)) ^ (2 * r) ^ m = z ^ (2 * r) :=
    _root_.funext fun A => det_pow_mul_prod_det_eq C fun l p => w l (ρ l (A l) p)
  have h4 := congrArg lie_hom_of_commutator h3
  rw [commutator_map_smul _ symmetric_shear_conjugation, commutator_height_pow_le, commutator_height_pow_le, product_invariant_eq_sum fun l e => d0 l (congrFun e 0)] at h4
  have h5 := power_series_map_of_derivations (a := z) (b := fun J : _ → _ => ∏ i, b i (J i)) (N := (card (Fin m → Fin r) ^ card (Fin m → Fin r)) ^ card (Fin m → Fin 2))
    (fun q => mul_ne_zero symmetric_shear_conjugation (pow_ne_zero _ (Finset.prod_ne_zero_iff.2 fun l _ => d0 l))
      ((congrFun h3 0).trans (by rw [q]; exact zero_pow (by omega))))
    (fun q => Finset.prod_ne_zero_iff.2 (fun i _ => hk i) (congrFun q k)) (pow_pos (pow_pos Fintype.card_pos _) _)
    (fun v A => by rw [Nat.cast_pow]; exact exists_column_choice_for_det_product v.1 (valuation_sum_perm_le v.1) b (e A))
    fun v A => (exists_column_choice_for_det_product v.1 (finite_place_sum_perm_le v) b (e A)).imp fun J h => h.trans_eq (by rw [one_pow, one_mul]; rfl)
  have abv_100 := Finset.sum_le_card_nsmul .univ (fun i => lie_hom_of_commutator (b i)) Θ fun i _ => hΘ i
  rw [product_invariant_eq_sum exi_122] at h5
  simp only [Finset.card_univ, Fintype.card_fun, Fintype.card_prod, Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow, Nat.cast_mul,
    Nat.cast_ofNat, Real.log_pow, mul_pow] at h4 h5 abv_100
  have r' : (0 : ℝ) < r := Nat.cast_pos.2 hr
  have h7 := mul_le_mul_of_nonneg_left (eta_100 r') (by positivity : (0 : ℝ) ≤ 2 ^ m * r ^ m * m)
  refine le_of_eq_of_le (Finset.sum_congr rfl fun l _ => congrArg lie_hom_of_commutator (_root_.funext (Fin.forall_fin_two.2 ⟨?_, ?_⟩)))
    (le_of_mul_le_mul_left (h4.trans_le ?_) (by positivity))
  · simp only [d, tendsto_inv_pow_at_top_zero]; rfl
  · simp only [d, r1]; rfl
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)
theorem det : modular_matrix_condition_4 := fun r m C w π Θ hC hw _ hΘ => by
  rcases r.eq_zero_or_pos with rfl | hr
  · refine (Finset.sum_eq_zero fun l _ => ?_).trans_le (by simp)
    rw [← affine_height_const (ι := Fin 2) 1]
    exact congrArg affineHeight_1 (_root_.funext fun h => by fin_cases h <;> simp)
  obtain ⟨K, C, w, rfl, rfl⟩ : ∃ (K : translated_modular_norm) (C' : Matrix _ _ K.F) (w' : Fin m → Fin 2 × Fin r → Fin r → K.F),
      C = C'.map (algebraMap K.F base_field) ∧ w = fun l p i => algebraMap K.F base_field (w' l p i) :=
    let x := Sum.elim (fun p : (Fin m → Fin r) × (Fin m → Fin r) => C p.1 p.2) fun p : Fin m × (Fin 2 × Fin r) × Fin r => w p.1 p.2.1 p.2.2
    ⟨.gen x, of fun I J => ⟨_, translated_modular_norm.coordinate_mem_generated_field x (inl (I, J))⟩, fun l p i => ⟨_, translated_modular_norm.coordinate_mem_generated_field x (inr (l, p, i))⟩, rfl, rfl⟩
  have e : ∀ {ι : Type} [Fintype ι] (x : ι → K.F) y, (∀ i, y i = algebraMap K.F base_field (x i)) → affineHeight_1 y = lie_hom_of_commutator x := fun x y h =>
    (congrArg affineHeight_1 (_root_.funext h)).trans (affine_height_embedding_1 K x)
  have d : ∀ l (f : Fin r → Fin 2 × Fin r), (of fun i j => algebraMap K.F base_field (w l (f i) j)).det =
      algebraMap K.F base_field (of fun i => w l (f i)).det := fun l f => ((algebraMap K.F base_field).map_det (of fun i => w l (f i))).symm
  refine (Finset.sum_congr rfl fun l _ => e _ _ (Fin.forall_fin_two.2 ⟨?_, ?_⟩)).trans_le (evaluated_matrix_inverse hr C w π Θ
    (fun z => hC (((algebraMap K.F base_field).map_det C).symm.trans ((congrArg _ z).trans (map_zero _))))
    (fun l h z => (hw l h).1 ((d l _).trans ((congrArg _ z).trans (map_zero _)))) fun i => (e _ _ fun I => ?_).ge.trans (hΘ i))
  · exact (Finset.prod_congr rfl fun (h : Fin 2) _ => d l fun i => (h, i)).trans (map_prod _ _ .univ).symm
  · exact (Finset.prod_congr rfl fun (h : Fin 2) _ => d l fun i => π l (h, i)).trans (map_prod _ _ .univ).symm
  rw [RingHom.map_mulVec]
  exact congrArg (fun v => (_ *ᵥ v) I) (_root_.funext fun J => (map_prod _ _ _).symm)

section
variable {σ : Type} {g k : ℕ} {P Q : MvPolynomial σ ℤ}
theorem bounded_rename_monomial_mul_var (h : Bounded_1 g P) (l : g ≤ k) : Bounded_1 k P := (block_diagonal_adjoint σ σ g k P P).1 l h
theorem bounded_constant {m : ℤ} (h : m.natAbs ≤ 2 ^ g) : Bounded_1 g (C m : MvPolynomial σ ℤ) := (block_diagonal_adjoint σ σ g g 0 0).2.2.2.1 m h
theorem uniform_arithmetic_bounds (h : Bounded_1 g P) (h' : Bounded_1 k Q) : Bounded_1 (g + k) (P * Q) := (block_diagonal_adjoint σ σ g k P Q).2.2.2.2.2.2.1 h h'
theorem bounded_pow (h : Bounded_1 g P) : ∀ i, Bounded_1 (g * i) (P ^ i)
  | 0 => (pow_zero P).symm ▸ bounded_constant (m := 1) le_rfl
  | i + 1 => (pow_succ P i).symm ▸ uniform_arithmetic_bounds (bounded_pow h i) h
theorem polynomial_sum_range_bound {f : ℕ → MvPolynomial σ ℤ} : ∀ n, (∀ i < n, Bounded_1 g (f i)) → Bounded_1 (g + n) (∑ i ∈ .range n, f i)
  | 0, _ => (block_diagonal_adjoint σ σ g 0 0 0).2.1
  | n + 1, h => (Finset.sum_range_succ f n).symm ▸ (block_diagonal_adjoint σ σ (g + n) 0 _ _).2.2.2.2.2.1 (polynomial_sum_range_bound n fun i l => h i (by omega))
    (bounded_rename_monomial_mul_var (h n (by omega)) (by omega))
theorem bounded_aeval_int {p : Polynomial ℤ} {n : ℕ} (h : Bounded_1 g P) (d : p.natDegree ≤ n) (c : ∀ i, (p.coeff i).natAbs ≤ 2 ^ k) :
    Bounded_1 (k + g * n + (n + 1)) (Polynomial.aeval P p) := by
  rw [Polynomial.aeval_eq_sum_range' (Nat.lt_succ_of_le d)]
  exact polynomial_sum_range_bound _ fun i l => (smul_eq_C_mul (P ^ i) (p.coeff i)).symm ▸ uniform_arithmetic_bounds (bounded_constant (c i)) (bounded_rename_monomial_mul_var (bounded_pow h i) (Nat.mul_le_mul_left _ (by omega)))
end
theorem antilinear_part_eq (g : ℕ) : ∃ E : ℕ → ℕ, E (T 4 g) ≤ T 18 g ∧ FieldPointFunctor.polynomial_log_height_bound E := by
  refine ⟨_, ?_, exists_factor_cyclic_quotient⟩
  refine flat_local_transfer_1 14 4 ?_
  generalize T 4 g = R
  have a : Le 6 R (((R + 1) ^ 3 + 1) ^ 5) := ((((Le.measure_singleton_eq_zero (j := 0) le_rfl).add Le.exists_exponential_counting_parameters).pow Le.exists_exponential_counting_parameters).add Le.exists_exponential_counting_parameters).pow Le.exists_exponential_counting_parameters
  have b : Le 6 R (10 ^ 15) := Le.pow (j := 4) Le.exists_exponential_counting_parameters Le.exists_exponential_counting_parameters
  have c := b.mul a
  generalize 10 ^ 15 * ((R + 1) ^ 3 + 1) ^ 5 = Z at c ⊢
  exact (Le.pow Le.exists_exponential_counting_parameters (Le.pow Le.exists_exponential_counting_parameters (Le.pow Le.exists_exponential_counting_parameters c))).add Le.exists_exponential_counting_parameters
attribute [local irreducible] T in
theorem shear_residue_pair : log_sum_bound_for_affine_relations := fun E Λ B _ _ _ _ n g mu y u H c ⟨d, dl, N, is_compatible_lie_extension, valuation_scale_dominates, hm⟩ bu H0 hy ne v j wed_100 hj α β => by
  classical
  have n0 : (N : E) ≠ 0 := Nat.cast_ne_zero.2 is_compatible_lie_extension.ne'
  have n1 : (1 : ℝ) ≤ N := Nat.one_le_cast.2 is_compatible_lie_extension
  have infinite_place_nat_cast_5 : ∀ p : InfinitePlace E, p N = N := fun p => by rw [← p.norm_embedding_eq]; simp
  have homogeneous_eval_ne_zero_and_place : ∀ l (p : InfinitePlace E), p (N * mu l) ≤ (N * N : ℕ) := fun l p => by
    rw [map_mul, infinite_place_nat_cast_5, Nat.cast_mul]; exact mul_le_mul_of_nonneg_left ((hm l).2 p) N.cast_nonneg
  choose P p1 p2 projection_eq_of_bracket_eq_zero transpose_mul_form_eq_form_mul using fun l => exists_bounded_integral_polynomial d (mul_pos is_compatible_lie_extension is_compatible_lie_extension) (hm l).1 (homogeneous_eval_ne_zero_and_place l)
  obtain ⟨𝓔, hE, finite_type_of_open_fiber_point⟩ := antilinear_part_eq g
  obtain ⟨x, hx⟩ : ∃ x, x = Sum.elim y mu := ⟨_, rfl⟩
  have G : ∀ {a} j, a ≤ g → Le j (T 0 g) a := fun _ h => .measure_singleton_eq_zero (exists_alg_hom_of_relations 0 h)
  obtain ⟨ρ, tendsto_inv_pow_at_top_zero, r1, t, r2, add_le_mul_add_div⟩ : ∃ ρ : Λ → MvPolynomial (Fin n ⊕ Λ) ℤ, (∀ l, Bounded_1 (T 4 g) (ρ l)) ∧ (∀ l, aeval x (ρ l) = 0) ∧
      ∃ t : Λ → E, (∀ l, t l ≠ 0) ∧ ∀ l o, aeval x (pderiv o (ρ l)) = if inr l = o then t l else 0 := by
    have q : ∀ l, aeval x (C (N : ℤ) * X (inr l) : MvPolynomial (Fin n ⊕ Λ) ℤ) = N * mu l := fun l => by simp [hx]
    refine ⟨fun l => Polynomial.aeval (C (N : ℤ) * X (inr l)) (P l), fun l => bounded_rename_monomial_mul_var (bounded_aeval_int (uniform_arithmetic_bounds (bounded_constant (g := g) (valuation_scale_dominates.trans Nat.lt_two_pow_self.le))
      ((block_diagonal_adjoint _ Λ 0 0 0 0).2.2.1 _)) (p1 l) fun i => (p2 l i).trans (Nat.pow_le_pow_right two_pos (?_ : _ ≤ (N * N + 1) * g))) (le_trans ?_
        (flat_local_transfer_1 4 0 ((((G 0 valuation_scale_dominates).mul (G 0 valuation_scale_dominates)).add ((G 0 le_rfl).add (.exists_exponential_counting_parameters (a := 4)))).mul (.mono ((G 0 le_rfl).add (.exists_exponential_counting_parameters (a := 1))))).mono)),
      fun l => (Polynomial.aeval_algHom_apply _ _ _).symm.trans ((q l).symm ▸ projection_eq_of_bracket_eq_zero l), _, fun l => mul_ne_zero (transpose_mul_form_eq_form_mul l) n0, fun l o => ?_⟩
    · exact (add_one_mul _ _).ge
    · nlinarith [Nat.zero_le (N * N)]
    rw [aev_100, q, pderiv_C_mul, pderiv_X, Pi.single_apply]
    split_ifs <;> simp
  rw [← hx] at wed_100 hj
  obtain rfl : (fun b => coordinate_minor (fun k : B × Fin n => v k.1 k.2) (fun s k => aeval x (pderiv (inl s) (u k.1 k.2))) fun i => (b, i)) = j :=
    _root_.funext fun b => (hj b).2.symm
  have cs : card (Fin n ⊕ Λ) ≤ g := by rw [Fintype.card_sum, Fintype.card_fin]; omega
  refine ((finite_type_of_open_fiber_point (T 4 g) _ Λ (B × Fin n) ρ (fun k => u k.1 k.2) (fun _ => 1) (by
      rw [Fintype.card_prod, Fintype.card_fin]
      exact flat_local_transfer_1 2 0 ((G 1 cs).add ((G 0 (by omega)).mul (G 0 (by omega)))))
    (fun i => bounded_rename_monomial_mul_var (tendsto_inv_pow_at_top_zero i) (Nat.lt_two_pow_self.le.trans Nat.lt_two_pow_self.le))
    (fun k => ⟨bounded_rename_monomial_mul_var (bu _ _) (le_iterate 4 g), bounded_constant (m := 1) Nat.one_le_two_pow⟩) E x
    (fun s => Sum.elim (fun t => if s = t then 1 else 0) 0) (fun k => v k.1 k.2) (fun s k => aeval x (pderiv (inl s) (u k.1 k.2))) ⟨r1, by
      rw [show (Matrix.of fun i j => aeval x (pderiv (inr j) (ρ i))) = .diagonal t from
        Matrix.ext fun i j => by simp [add_le_mul_add_div, diagonal_apply], det_diagonal]
      exact Finset.prod_ne_zero_iff.2 fun i _ => r2 i, fun _ _ => rfl, fun s i => by simp [Fintype.sum_sum_type, add_le_mul_add_div]⟩
    (fun k => by simp [wed_100]) fun s k => by simp [Fintype.sum_sum_type]).resolve_left
      (fun ⟨Q, q0, bracket_quadratic_form_le, definable_formula_exists_arrays⟩ => ne ⟨Q, q0, bounded_rename_monomial_mul_var bracket_quadratic_form_le (box_integer_coordinates hE), by rwa [hx] at definable_formula_exists_arrays⟩) (fun w i => (α w, i)) (fun w i => (β w, i))
      (fun _ => (hj _).1) fun _ => (hj _).1).trans ?_
  have d0 := number_field_finrank_pos E
  have h1 := Finset.sum_le_card_nsmul .univ (fun l => logHeight₁ (x l)) (finrank ℚ E * (H + (N * N : ℕ))) fun l _ => by
    rw [logHeight₁_eq_logHeight, logHeight_swap, hx]
    refine (div_le_iff₀' d0).1 ?_
    rcases l with i | l
    · exact (hy i).trans (le_add_of_nonneg_right (Nat.cast_nonneg _))
    have := power_series_map_of_derivations (a := (N : E) • ![1, mu l]) (b := (1 : Unit → E)) (fun z => n0 ((mul_one _).symm.trans (congrFun z 0))) one_ne_zero
      (mul_pos is_compatible_lie_extension is_compatible_lie_extension) (fun p => Fin.forall_fin_two.2 ⟨⟨(), by simp [infinite_place_nat_cast_5, is_compatible_lie_extension, n1]⟩, (), by simpa using homogeneous_eval_ne_zero_and_place l p⟩)
      fun p => Fin.forall_fin_two.2 ⟨⟨(), by simpa using finite_place_nat_le_one p N⟩, (), by simpa using abs_le_one_of_is_integral p (hm l).1⟩
    rw [commutator_map_smul _ n0, lie_hom_of_commutator.eq_1 1, logHeight_one, zero_div] at this
    exact this.trans (add_le_add H0 (eta_100 (Nat.cast_pos.2 (mul_pos is_compatible_lie_extension is_compatible_lie_extension))))
  have h2 : N * N + 𝓔 (T 4 g) * (𝓔 (T 4 g)).factorial * 3 * (g + g) ≤ T 30 g :=
    have a : ∀ {a} j, a ≤ g → Le j (T 18 g) a := fun _ h => .measure_singleton_eq_zero (exists_alg_hom_of_relations 18 h)
    flat_local_transfer_1 6 18 (((a 4 valuation_scale_dominates).mul (a 4 valuation_scale_dominates)).add ((((Le.measure_singleton_eq_zero hE).mul (Le.measure_singleton_eq_zero hE).norm_group_error_le).mul .exists_exponential_counting_parameters).mul ((a 3 le_rfl).add (a 3 le_rfl))))
  refine le_trans (add_le_add ?_ (mul_le_mul_of_nonneg_left ((ArithmeticPolynomials_5.B.ArithmeticPlaces.intertwining_operator_comparison _).trans (mul_le_mul_of_nonneg_left
    (add_le_add (Nat.cast_le.2 d) dl) (Nat.cast_nonneg _))) d0.le)) ((mul_add _ (H + (N * N : ℕ)) _).ge.trans
      (mul_le_mul_of_nonneg_left ((add_assoc _ _ _).trans_le (add_le_add le_rfl (by exact_mod_cast h2))) d0.le))
  rw [one_div_mul_eq_div, div_le_iff₀' (by positivity), ← Nat.cast_succ, ← nsmul_eq_mul]
  exact h1.trans (nsmul_le_nsmul_left (by positivity) ((exists_alg_hom_of_relations 4 cs).trans (Nat.le_succ _)))

end
end ValuedPolynomialAlgebra.LocalPolynomialBounds
