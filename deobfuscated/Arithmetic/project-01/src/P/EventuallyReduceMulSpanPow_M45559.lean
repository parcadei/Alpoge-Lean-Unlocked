import P.InvariantSiegelFamily_M05671
import P.ExistsAdjoinCoeffsOfValuationCover_M91646
set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ArithmeticPolynomials_5.B.ArithmeticPlaces
open MvPolynomial Module ValuedFieldExtensions_6 E291425 w_arith.V.EffectiveForm_1 Height NumberField
open w_arith.V (FieldValuedPoint)
open Fintype (card)
noncomputable section

variable {σ τ L F : Type} {g g' : ℕ} {P Q : MvPolynomial σ ℤ}
theorem hom_200 {j k n x y : ℕ} (h : y ≤ T k x) (e : j + k + 1 ≤ n := by omega) : T j y ≤ T n x := box_integer_coordinates (growth_comp_le h) e le_rfl
theorem card_self_prod_le (g : ℕ) : (g + 65536) * (g + 65536) ≤ T 1 g := reduced_gram_coordinate_bound (contains_special_linear_growth 0 g)
attribute [local irreducible] T
theorem bounded_mv_polynomial_mono (a : Bounded_1 g P) (h : g ≤ g') : Bounded_1 g' P := (block_diagonal_adjoint σ σ g g' P P).1 h a
theorem variable_degree_and_coeff_sum_le (i : σ) : Bounded_1 1 (X i : MvPolynomial σ ℤ) := (block_diagonal_adjoint σ σ 0 0 0 0).2.2.1 i
theorem evr_100 : Bounded_1 g (1 : MvPolynomial σ ℤ) := (block_diagonal_adjoint σ σ g g 0 0).2.2.2.1 1 Nat.one_le_two_pow
theorem bounded_add_succ (a : Bounded_1 g P) (b : Bounded_1 g Q) : Bounded_1 (g + 1) (P + Q) := (block_diagonal_adjoint σ σ g g P Q).2.2.2.2.2.1 a b
theorem matrix_bound_mul_1 (a : Bounded_1 g P) (b : Bounded_1 g' Q) : Bounded_1 (g + g') (P * Q) := (block_diagonal_adjoint σ σ g g' P Q).2.2.2.2.2.2.1 a b
theorem exists_strict_derivative_rank_one_update (a : Bounded_1 g P) (i : σ) : Bounded_1 (2 * g) (pderiv i P) := (block_diagonal_adjoint σ σ g g P P).2.2.2.2.2.2.2.2.1 a i
theorem bounded_mv_polynomial_rename (a : Bounded_1 g P) (e : σ → τ) : Bounded_1 g (rename e P) := (block_diagonal_adjoint σ τ g g P P).2.2.2.2.2.2.2.2.2.1 a e
variable [Field L] [Field F] {w : τ → L} {x y : L} {c d : F} {z : FieldValuedPoint L F}
theorem quotient_size_monotone (a : Quo_100 g w x) (h : g ≤ g') : Quo_100 g' w x := let ⟨p, q, a, b, e⟩ := a; ⟨p, q, bounded_mv_polynomial_mono a h, bounded_mv_polynomial_mono b h, e⟩
theorem coordinate_field_aeval (a : Bounded_1 g P) (e : σ → τ) : Quo_100 g w (aeval (w ∘ e) P) := ⟨_, 1, bounded_mv_polynomial_rename a e, evr_100, by simp, by simp [aeval_rename]⟩
theorem bracket_quadratic_form_le : Quo_100 g w 1 := ⟨1, 1, evr_100, evr_100, by simp, by simp⟩
theorem normalized_inverse_mul : Quo_100 g w x → Quo_100 g' w y → Quo_100 (g + g') w (x * y) := fun ⟨_, _, a, b, n, e⟩ ⟨_, _, a', b', n', e'⟩ =>
  ⟨_, _, matrix_bound_mul_1 a a', matrix_bound_mul_1 b b', by rw [map_mul]; exact mul_ne_zero n n', by rw [map_mul, map_mul, mul_mul_mul_comm, e, e']⟩
theorem computable_inv (h : Quo_100 g w x) : Quo_100 g w x⁻¹ := by
  obtain rfl | n := eq_or_ne x 0
  · rwa [inv_zero]
  obtain ⟨p, q, a, b, m, e⟩ := h
  exact ⟨q, p, b, a, e ▸ mul_ne_zero m n, by rw [← e, mul_inv_cancel_right₀ n]⟩
theorem computable_neg_1 : Quo_100 g w x → Quo_100 g w (-x) := fun ⟨p, q, a, b, n, e⟩ =>
  ⟨-p, q, (block_diagonal_adjoint τ τ g g p p).2.2.2.2.1 a, b, n, by rw [mul_neg, e, map_neg]⟩
theorem computable_pointwise_add_3 : Quo_100 g w x → Quo_100 g' w y → Quo_100 (g + g' + 1) w (x + y) := fun ⟨_, _, a, b, n, e⟩ ⟨_, _, a', b', n', e'⟩ =>
  ⟨_, _, bounded_add_succ (matrix_bound_mul_1 a b') (matrix_bound_mul_1 b a'), bounded_mv_polynomial_mono (matrix_bound_mul_1 b b') (Nat.le_succ _), by rw [map_mul]; exact mul_ne_zero n n', by
    rw [map_add, map_mul, map_mul, map_mul, ← e, ← e']; ring⟩
theorem quot_size_prod {f : σ → L} (h : ∀ i, Quo_100 g w (f i)) (s : Finset σ) : Quo_100 (s.card * g) w (∏ i ∈ s, f i) := by
  induction s using Finset.cons_induction with
  | empty => exact bracket_quadratic_form_le
  | cons i s n ih => rw [Finset.prod_cons, Finset.card_cons, add_one_mul, mul_comm (f i)]; exact normalized_inverse_mul ih (h i)
theorem computable_pow_of_computable_exponent (h : Quo_100 g w x) (n : ℕ) : Quo_100 (n * g) w (x ^ n) := by simpa using quot_size_prod (fun _ => h) (Finset.range n)
theorem quot_of_size_sum {f : σ → L} (h : ∀ i, Quo_100 g w (f i)) (s : Finset σ) : Quo_100 (s.card * (g + 1)) w (∑ i ∈ s, f i) := by
  induction s using Finset.cons_induction with
  | empty => exact ⟨0, 1, (block_diagonal_adjoint τ τ _ 0 0 0).2.1, evr_100, by simp, by simp⟩
  | cons i s n ih => rw [Finset.sum_cons, Finset.card_cons, add_one_mul, add_comm (f i)]; exact computable_pointwise_add_3 ih (h i)
theorem coordinate_field_of_matrix [Fintype σ] [DecidableEq σ] {A : Matrix σ σ L} (h : ∀ i j, Quo_100 g w (A i j)) :
    Quo_100 ((card σ).factorial * (card σ * g + 1)) w A.det := by
  rw [Matrix.det_apply, ← Fintype.card_perm]
  refine quot_of_size_sum (fun s => ?_) _
  have := quot_size_prod (fun i => h (s i) i) .univ
  rcases Int.units_eq_one_or s.sign with e | e <;> rw [e]
  exacts [by rwa [one_smul], by rw [Units.neg_smul, one_smul]; exact computable_neg_1 this]
theorem encard_bounded_polynomial_pairs_le [Fintype σ] (h : finite_valuation_condition_4) : ({H : MvPolynomial σ ℤ | Bounded_1 g H} ×ˢ {H : MvPolynomial σ ℤ | Bounded_1 g H}).encard ≤
    (T 8 (g + card σ) * T 8 (g + card σ) : ℕ) := by
  rw [Set.encard_prod, Nat.cast_mul]; exact mul_le_mul' (h σ g) (h σ g)
theorem exists_fintype_card_le {α : Type} {S : Set α} {n : ℕ} (h : S.encard ≤ n) : ∃ _ : Fintype S, card S ≤ n :=
  have := (Set.finite_of_encard_le_coe h).fintype
  ⟨this, by rwa [Set.encard_eq_coe_toFinset_card, Set.toFinset_card, Nat.cast_le] at h⟩
def GermExpressionBound (z : FieldValuedPoint L F) (x : L) (c : F) : Prop := ∃ a : z.A, a.1 = x ∧ z.φ a = c
theorem map_aeval_eq_zero_of_ker_le (h : x ∈ z.A) : GermExpressionBound z x (z.val x) := ⟨⟨x, h⟩, rfl, (AlgebraicCoordinates_1.arithmetic_valuation_hypothesis_3.val_eq_hom z ⟨x, h⟩).symm⟩
namespace GermExpressionBound
theorem val : GermExpressionBound z x c → z.val x = c := by rintro ⟨a, rfl, rfl⟩; exact AlgebraicCoordinates_1.arithmetic_valuation_hypothesis_3.val_eq_hom z a
theorem exists_bounded_local_ideal_expansion : GermExpressionBound z 0 c → c = 0 := fun ⟨_, e, f⟩ => f.symm.trans ((congrArg z.φ (Subtype.ext e)).trans (map_zero _))
theorem mul : GermExpressionBound z x c → GermExpressionBound z y d → GermExpressionBound z (x * y) (c * d) := by rintro ⟨a, rfl, rfl⟩ ⟨b, rfl, rfl⟩; exact ⟨a * b, rfl, map_mul _ _ _⟩
theorem fg_adjoin_and_is_transcendence_basis : GermExpressionBound z x c → GermExpressionBound z y d → GermExpressionBound z (x - y) (c - d) := by rintro ⟨a, rfl, rfl⟩ ⟨b, rfl, rfl⟩; exact ⟨a - b, rfl, map_sub _ _ _⟩
theorem pow (n : ℕ) : GermExpressionBound z x c → GermExpressionBound z (x ^ n) (c ^ n) := by rintro ⟨a, rfl, rfl⟩; exact ⟨a ^ n, rfl, map_pow _ _ _⟩
theorem exi_104 (h : GermExpressionBound z x c) (n : x ≠ 0) (m : x⁻¹ ∈ z.A) : c ≠ 0 ∧ GermExpressionBound z x⁻¹ c⁻¹ := by
  obtain ⟨a, rfl, rfl⟩ := h
  have := AlgebraicCoordinates_1.arithmetic_valuation_hypothesis_3.exists_adjoin_coeffs_of_valuation_cover z a n m
  exact ⟨left_ne_zero_of_mul_eq_one this, ⟨_, m⟩, rfl, eq_inv_of_mul_eq_one_right this⟩
theorem ev {ξ : σ → L} {t : σ → F} (h : ∀ l, GermExpressionBound z (ξ l) (t l)) (P : MvPolynomial σ ℤ) : GermExpressionBound z (aeval ξ P) (aeval t P) := by
  choose a e f using h
  exact ⟨aeval a P, _root_.funext e ▸ AlgebraicCoordinates_1.arithmetic_valuation_hypothesis_3.map_aeval_of_commutes z.A.subtype a P, _root_.funext f ▸ AlgebraicCoordinates_1.arithmetic_valuation_hypothesis_3.map_aeval_of_commutes z.φ a P⟩
theorem det [Fintype σ] [DecidableEq σ] {A : Matrix σ σ L} {B : Matrix σ σ F} (h : ∀ i j, GermExpressionBound z (A i j) (B i j)) : GermExpressionBound z A.det B.det := by
  choose a e f using h
  exact ⟨(Matrix.of a).det, (z.A.subtype.map_det _).trans (congrArg _ (Matrix.ext e)), (z.φ.map_det _).trans (congrArg _ (Matrix.ext f))⟩
end GermExpressionBound
section
variable (f : AbsoluteValue F ℝ) {t : σ → F} {δ : ℝ}
theorem apply_eq_apply_nat_abs (c : ℤ) : f c = f c.natAbs := by
  rcases Int.natAbs_eq c with e | e <;> conv_lhs => rw [e]
  exacts [by rw [Int.cast_natCast], by rw [Int.cast_neg, f.map_neg, Int.cast_natCast]]
theorem compare_compatible_matrix_images (h : ∀ l, f (t l) < δ) (d : δ ≤ 1) {α : σ →₀ ℕ} (n : α ≠ 0) : f (∏ l ∈ α.support, t l ^ α l) < δ := by
  classical
  obtain ⟨l, m⟩ := Finsupp.support_nonempty_iff.2 n
  rw [← Finset.mul_prod_erase _ _ m, map_mul, map_pow]
  refine ((mul_le_of_le_one_right (by positivity) (Finset.prod_induction _ (fun x => f x ≤ 1) (fun a b p q => (f.map_mul a b).trans_le
    (mul_le_one₀ p (f.nonneg _) q)) (map_one f).le fun i _ => ?_)).trans
    (pow_le_of_le_one (f.nonneg _) ((h l).le.trans d) (Finsupp.mem_support_iff.1 m))).trans_lt (h l)
  rw [map_pow]; exact pow_le_one₀ (f.nonneg _) ((h i).le.trans d)
theorem algebraic_relation_of_cofinite_specializations [DecidableEq σ] (e : aeval t P = 0) (n : P.coeff 0 ≠ 0) :
    f (P.coeff 0).natAbs = f (∑ α ∈ P.support.erase 0, P.coeff α * ∏ l ∈ α.support, t l ^ α l) := by
  rw [aeval_def, eval₂_eq, ← Finset.add_sum_erase _ _ (mem_support_iff.2 n)] at e
  rw [← apply_eq_apply_nat_abs, ← f.map_neg]
  exact congrArg f (neg_eq_of_add_eq_zero_right (by simpa using e))
end
variable [NumberField F] {t : σ → F} (b : Bounded_1 g P) (e : aeval t P = 0) (n : P.coeff 0 ≠ 0)
theorem infinite_place_nat_cast_5 (v : InfinitePlace F) (n : ℕ) : v n = n := by rw [← v.norm_embedding_eq, map_natCast, Complex.norm_natCast]
theorem sum_place_weights_le {N : ℕ} (h : (N : F) ≠ 0) : ∑ w ∈ (finite_valuation_ne_one_1 h).toFinset, ranked_value_space_of_polynomial_relations w ≤ finrank ℚ F * Real.log N := by
  have e := log_product_formula_1 h
  rw [finsum_eq_sum_of_support_subset (s := (finite_valuation_ne_one_1 h).toFinset) _ fun w k => (Set.Finite.mem_toFinset _).2 fun e => k (by
    simp only [e, Real.log_one])] at e
  simp only [infinite_place_nat_cast_5] at e
  rw [← Finset.sum_mul, ← Nat.cast_sum, InfinitePlace.sum_mult_eq] at e
  rw [eq_neg_of_add_eq_zero_left e, ← Finset.sum_neg_distrib]
  refine Finset.sum_le_sum fun w k => neg_le_neg (Real.log_le_log (FinitePlace.pos_iff.2 h) ?_)
  obtain ⟨m, rfl⟩ := ((finite_place_prime_and_dvd_iff w).2 N).1 ((finite_place_nat_le_one w N).lt_of_ne ((Set.Finite.mem_toFinset _).1 k))
  rw [Nat.cast_mul, map_mul]
  exact mul_le_of_le_one_right (apply_nonneg w _) (finite_place_nat_le_one w m)
include b e n
theorem embedding_norm_bound_of_galois_bounds (v : InfinitePlace F) : ∃ l, ((2 ^ g).factorial : ℝ)⁻¹ ≤ v.1 (t l) := by
  classical
  by_contra! h
  have is_compatible_lie_extension : (0 : ℝ) < (2 ^ g).factorial := Nat.cast_pos.2 (Nat.factorial_pos _)
  have h1 := (algebraic_relation_of_cofinite_specializations v.1 e n).trans_le ((v.1.sum_le _ _).trans (Finset.sum_le_sum fun α m => (v.1.map_mul _ _).trans_le (mul_le_mul
    ((apply_eq_apply_nat_abs v.1 _).trans (infinite_place_nat_cast_5 v _)).le (compare_compatible_matrix_images v.1 h (inv_le_one_of_one_le₀ (Nat.one_le_cast.2 (Nat.factorial_pos _)))
    (Finset.ne_of_mem_erase m)).le (v.1.nonneg _) (Nat.cast_nonneg _))))
  have h2 := b.2.trans (Nat.self_le_factorial _)
  rw [← Finset.add_sum_erase _ _ (mem_support_iff.2 n)] at h2
  rw [show v.1 _ = _ from infinite_place_nat_cast_5 v _, ← Finset.sum_mul, ← Nat.cast_sum, le_mul_inv_iff₀ is_compatible_lie_extension, ← Nat.cast_mul, Nat.cast_le] at h1
  have := Int.natAbs_pos.2 n
  nlinarith
theorem exists_coordinate_valuation_ge (v : FinitePlace F) : ∃ l, v ((2 ^ g).factorial : ℕ) ≤ v.1 (t l) := by
  classical
  by_contra! h
  obtain ⟨m, k⟩ := Nat.dvd_factorial (Int.natAbs_pos.2 n)
    ((Finset.single_le_sum (f := fun a => (P.coeff a).natAbs) (fun _ _ => Nat.zero_le _) (mem_support_iff.2 n)).trans b.2)
  refine ((algebraic_relation_of_cofinite_specializations v.1 e n).trans_lt (Finset.sum_induction _ (fun x => v x < v ((2 ^ g).factorial : ℕ))
    (fun x y p q => (v.add_le x y).trans_lt (max_lt p q)) ((map_zero v).trans_lt (FinitePlace.pos_iff.2 (Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _))))
    fun α u => (map_mul v _ _).trans_lt ((mul_le_of_le_one_left (apply_nonneg v _) ((apply_eq_apply_nat_abs v.1 _).trans_le (finite_place_nat_le_one v _))).trans_lt
      (compare_compatible_matrix_images v.1 h (finite_place_nat_le_one v _) (Finset.ne_of_mem_erase u))))).not_ge ?_
  rw [k, Nat.cast_mul, map_mul]
  exact mul_le_of_le_one_right (apply_nonneg v _) (finite_place_nat_le_one v m)

omit b e n in
theorem valuation_of_polynomial_conditions (al : alg_of_size_of_invariant_siegel_quot) (cd : finite_valuation_condition_4) (symplectic_comparison_of_auxiliary_bounds : bounded_relation_of_valuation_cover) : complex_tuple_condition_1 := by
  intro L F τ κ ι ι' B κ' _ _ _ _ _ _ _ _ _ _ g r y w z a b g₀ j u C pro_100 weierstrass_invariants_and_torsion_mem transfer_definable_iff_from_distinguished_model a0 symmetric_shear_conjugation skew_adjoint_of_hermitian_contraction twisted_power_sum_condition loc fs
  have s0 : r * g + g + (g + g) + g ≤ T 1 g := le_trans (by nlinarith) (card_self_prod_le g)
  generalize hs : r * g + g + (g + g) = s at s0
  have integral_and_residue_independent : g ≤ s := by omega
  have mem : ∀ {x}, Quo_100 s w x → x ∈ z.A := fun h => transfer_definable_iff_from_distinguished_model _ (quotient_size_monotone h (box_integer_coordinates ((Nat.le_add_right _ _).trans s0)))
  have inv := fun {x} (h : Quo_100 g w x) n => (map_aeval_eq_zero_of_ker_le (mem (quotient_size_monotone h integral_and_residue_independent))).exi_104 n (mem (computable_inv (quotient_size_monotone h integral_and_residue_independent)))
  have q0 := skew_adjoint_of_hermitian_contraction g₀ (.inl rfl)
  have bracket_quadratic_form_le := fun i => skew_adjoint_of_hermitian_contraction _ (.inr (.inl ⟨i, rfl⟩))
  have definable_formula_exists_arrays := fun i => skew_adjoint_of_hermitian_contraction _ (.inr (.inr ⟨i, rfl⟩))
  have key : ∀ (f : AbsoluteValue F ℝ) (δ : ℝ), 0 < δ → (∀ (σ : Type) (P : MvPolynomial σ ℤ) (t : σ → F), Bounded_1 (T 33 g) P →
      aeval t P = 0 → P.coeff 0 ≠ 0 → ∃ l, δ ≤ f (t l)) → ∃ β, (∀ i, δ ≤ f (z.val (u β i)) ∧ δ ≤ (f (z.val (u β i)))⁻¹) ∧
      δ * ⨆ i, f (z.val g₀ * z.val (a i)) ≤ f (z.val (j β) ^ r) * ⨆ i, f (z.val (b i)) := fun f δ d0 h => by
    obtain ⟨_, c⟩ := exists_fintype_card_le (S := {x | Quo_100 s w x ∧ f (z.val x) < δ}) (le_trans (Set.encard_le_encard (by
      rintro x ⟨⟨p, q, a, b, n, e⟩, -⟩
      exact ⟨(p, q), ⟨a, b⟩, (eq_div_of_mul_eq n ((mul_comm _ _).trans e)).symm⟩))
      ((Set.encard_image_le (fun p : _ × _ => aeval w p.1 / aeval w p.2) _).trans (encard_bounded_polynomial_pairs_le (g := s) cd)))
    have shifted_commutator_sandwich_eq_zero : T 8 (s + card κ) ≤ T 10 g := hom_200 (le_trans (by have := pro_100.2.1; omega) s0)
    obtain ⟨O, o, k⟩ : ∃ O : ValuationSubring L, (∀ q : ℚ, (q : L) ∈ O) ∧ ∀ x, Quo_100 s w x → 1 ≤ O.valuation x → δ ≤ f (z.val x) := by
      by_contra! n
      obtain ⟨R, r1, r2, add_le_mul_add_div⟩ := symplectic_comparison_of_auxiliary_bounds L τ {x | Quo_100 s w x ∧ f (z.val x) < δ} (T 12 g) y (↑) ⟨pro_100.1, flat_local_transfer_1 2 10
        ((Le.measure_singleton_eq_zero (exists_alg_hom_of_relations 10 (by have := pro_100.2.1; omega))).add (((Le.measure_singleton_eq_zero shifted_commutator_sandwich_eq_zero).mul (Le.measure_singleton_eq_zero shifted_commutator_sandwich_eq_zero)).hei_100 c)), fun l =>
        (al L τ κ s y w l ⟨pro_100.1, pro_100.2.1.trans integral_and_residue_independent, fun l => (pro_100.2.2 l).imp fun _ h => ⟨h.1, bounded_mv_polynomial_mono h.2.1 integral_and_residue_independent, h.2.2⟩⟩ l.2.1).imp fun _ h =>
          ⟨h.1, bounded_mv_polynomial_mono h.2.1 (box_integer_coordinates ((transform_mono le_rfl (Nat.le_add_right _ _)).trans shifted_commutator_sandwich_eq_zero)), h.2.2⟩⟩
        fun O o => let ⟨x, p, q, t⟩ := n O o; ⟨⟨x, p, t⟩, q⟩
      obtain ⟨l, m⟩ := h _ R (fun l => z.val l.1) (bounded_mv_polynomial_mono r1 (hom_200 le_rfl)) (GermExpressionBound.exists_bounded_local_ideal_expansion (z := z) (by
        rw [← r2]; exact GermExpressionBound.ev (fun l => map_aeval_eq_zero_of_ker_le (mem l.2.1)) R)) add_le_mul_add_div
      exact m.not_gt l.2.2
    obtain ⟨β, u1, mem_subfield_of_algebraic_sequence⟩ := loc O o
    obtain ⟨-, derivation_coordinate_eq_sum, deriv_eq_sub_base_value⟩ := twisted_power_sum_condition β
    have p : 0 ≤ f (z.val (j β) ^ r) * ⨆ i, f (z.val (b i)) := mul_nonneg (f.nonneg _) (Real.iSup_nonneg fun _ => f.nonneg _)
    refine ⟨β, fun i => ⟨k _ (quotient_size_monotone (deriv_eq_sub_base_value i).2 integral_and_residue_independent) (u1 i).ge, ?_⟩, (le_div_iff₀' d0).1 (Real.iSup_le (fun i => (le_div_iff₀' d0).2 ?_) (by positivity))⟩
    · rw [← map_inv₀, ← (inv (deriv_eq_sub_base_value i).2 (deriv_eq_sub_base_value i).1).2.val]
      exact k _ (computable_inv (quotient_size_monotone (deriv_eq_sub_base_value i).2 integral_and_residue_independent)) (by rw [map_inv₀, u1, inv_one])
    obtain e | e := eq_or_ne (a i) 0
    · rwa [e, (map_aeval_eq_zero_of_ker_le z.A.zero_mem).exists_bounded_local_ideal_expansion, mul_zero, map_zero, mul_zero]
    have v0 : 0 < O.valuation (g₀ * a i) := (Valuation.pos_iff _).2 (mul_ne_zero symmetric_shear_conjugation e)
    have triple_sub_one_mul_eq_zero := ((map_mul _ _ _).trans_le (mul_le_mul' le_rfl (Finset.le_sup (f := fun i => O.valuation (a i)) (Finset.mem_univ i)))).trans mem_subfield_of_algebraic_sequence
    obtain ⟨l, -, m⟩ := Finset.exists_mem_eq_sup (.univ : Finset ι') (Finset.nonempty_iff_ne_empty.2 fun c => v0.not_ge (by
      rwa [sup_coordinate_valuation, c, Finset.sup_empty, bot_eq_zero, mul_zero] at triple_sub_one_mul_eq_zero)) fun i => O.valuation (b i)
    have := k _ (hs ▸ normalized_inverse_mul (normalized_inverse_mul (computable_pow_of_computable_exponent derivation_coordinate_eq_sum r) (definable_formula_exists_arrays l)) (normalized_inverse_mul (computable_inv q0) (computable_inv (bracket_quadratic_form_le i)))) (by
      rw [← mul_inv, map_mul, map_inv₀, le_mul_inv_iff₀ v0, one_mul, map_mul _ (_ ^ r), map_pow, ← m]; exact triple_sub_one_mul_eq_zero)
    rw [((((map_aeval_eq_zero_of_ker_le (mem (quotient_size_monotone derivation_coordinate_eq_sum integral_and_residue_independent))).pow r).mul (map_aeval_eq_zero_of_ker_le (mem (quotient_size_monotone (definable_formula_exists_arrays l) integral_and_residue_independent)))).mul ((inv q0 symmetric_shear_conjugation).2.mul (inv (bracket_quadratic_form_le i) e).2)).val, ← mul_inv,
      map_mul, map_inv₀, le_mul_inv_iff₀ (f.pos (mul_ne_zero (inv q0 symmetric_shear_conjugation).1 (inv (bracket_quadratic_form_le i) e).1)), map_mul f (_ ^ r)] at this
    exact this.trans (mul_le_mul_of_nonneg_left (le_ciSup (f := fun i => f (z.val (b i))) (Finite.bddAbove_range _) l) (f.nonneg _))
  obtain ⟨N, hN⟩ : ∃ N, N = (2 ^ T 33 g).factorial := ⟨_, rfl⟩
  have is_compatible_lie_extension : 0 < N := hN ▸ Nat.factorial_pos _
  have exists_symplectic_action_with_shift : (0 : ℝ) < N := Nat.cast_pos.2 is_compatible_lie_extension
  have N2 : (N : F) ≠ 0 := Nat.cast_ne_zero.2 is_compatible_lie_extension.ne'
  have hi := fun v : InfinitePlace F => key v.1 _ (inv_pos.2 exists_symplectic_action_with_shift) fun _ _ _ p q s => hN ▸ embedding_norm_bound_of_galois_bounds p q s v
  have hf := fun v : FinitePlace F => key v.1 _ (FinitePlace.pos_iff.2 N2) fun _ _ _ p q s => hN ▸ exists_coordinate_valuation_ge p q s v
  have h0 := fun β => And.intro (inv (twisted_power_sum_condition β).2.1 (twisted_power_sum_condition β).1).1 fun i => (inv ((twisted_power_sum_condition β).2.2 i).2 ((twisted_power_sum_condition β).2.2 i).1).1
  have a1 : (fun i => z.val g₀ * z.val (a i)) ≠ 0 := let ⟨i, e⟩ := Function.ne_iff.1 a0
    Function.ne_iff.2 ⟨i, mul_ne_zero (inv q0 symmetric_shear_conjugation).1 (inv (bracket_quadratic_form_le i) e).1⟩
  have m := ranked_value_uniform_bound a1 (b := fun i => z.val (b i)) (fun e => by
      obtain ⟨v⟩ : Nonempty (InfinitePlace F) := inferInstance
      obtain ⟨β, -, h⟩ := hi v
      simp only [show ∀ i, z.val (b i) = 0 from congrFun e, map_zero, Real.iSup_const_zero, mul_zero] at h
      exact (mul_pos (inv_pos.2 exists_symplectic_action_with_shift) (iSup_weight_pos v.1 (fun _ => v.1.pos) a1)).not_ge h) _ _ h0 C
    (fun α β => by simpa using algebra_map_mem_ranked_space (F' := F) _ _ h0 C fs α β) r 0 N is_compatible_lie_extension (fun v => (hi v).imp fun _ h => (inv_mul_le_iff₀ exists_symplectic_action_with_shift).1 h.2)
    (fun v => (hf v).imp fun _ h => h.2) ∅ (finite_valuation_ne_one_1 N2).toFinset (fun _ h => absurd h (Finset.notMem_empty _)) fun v h => by
      obtain ⟨β, p, q⟩ := hf v
      rw [show v N = 1 from by_contra fun z => h ((Set.Finite.mem_toFinset _).2 z)] at p q
      exact ⟨β, fun i => le_antisymm ((one_le_inv₀ (one_pos.trans_le (p i).1)).1 (p i).2) (p i).1, (one_mul _).ge.trans q⟩
  rw [show logHeight (fun i => z.val g₀ * z.val (a i)) = _ from logHeight_smul_eq_logHeight (fun i => z.val (a i)) (inv q0 symmetric_shear_conjugation).1] at m
  have l1 : (((2 + r) * N : ℕ) : ℝ) ≤ (T 50 g : ℕ) := Nat.cast_le.2 (hN ▸ flat_local_transfer_1 5 33
    (((Le.exists_exponential_counting_parameters (j := 3)).add (Le.measure_singleton_eq_zero (exists_alg_hom_of_relations 33 weierstrass_invariants_and_torsion_mem))).mul (((Le.exists_exponential_counting_parameters (j := 0)).pow (Le.measure_singleton_eq_zero le_rfl)).norm_group_error_le)))
  rw [Nat.cast_mul, Nat.cast_add, Nat.cast_ofNat] at l1
  have exists_square_decomposition_of_quartic := mul_le_mul_of_nonneg_left (sum_place_weights_le N2) (Nat.cast_nonneg r)
  have exi_119 := mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_left (Real.log_le_self exists_symplectic_action_with_shift.le) (add_nonneg zero_le_two (Nat.cast_nonneg r))).trans
    l1) (Nat.cast_nonneg (finrank ℚ F))
  simp only [Nat.cast_zero, zero_mul, add_zero] at m
  linarith

end
end ArithmeticPolynomials_5.B.ArithmeticPlaces
