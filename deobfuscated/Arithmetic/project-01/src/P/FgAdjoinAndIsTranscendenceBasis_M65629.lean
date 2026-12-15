import P.AffineRelationSystem_M41489
import P.GOfLefschetzAndSymmetricOperators_M56709
import P.BoundedMono_M15703
import P.MatrixSubmoduleBoundCombined_M40629
import P.ExistsPolynomialLiftWithSupport_M43795
set_option autoImplicit false

namespace ValuedPolynomialAlgebra.P
end ValuedPolynomialAlgebra.P
namespace AlgebraicCoordinates.P
open ValuedPolynomialAlgebra ValuedPolynomialAlgebra.P
variable [lie_coordinate_transform]
open MvPolynomial hiding funext
open ValuedFieldExtensions_6 E291425 ValuedFieldExtensions_3 ArithmeticPolynomials_5 w_arith.V.EffectiveForm_1 ArithmeticPolynomials_5.C.PolynomialCoefficients_5 Finset
noncomputable section
attribute [local irreducible] ArithmeticPolynomials_5.exists_ring_maps_with_nilpotent_images
variable {A B : Type} {M e : ℕ}
theorem map_separating_valuation_expression [CommRing A] [CommRing B] (φ : A →+* B) (c : (Fin (M + 1) → Fin (e + 1)) → A) (x : Fin (M + 1) → A) :
    φ (finite_of_separating_valuations c x) = finite_of_separating_valuations (fun μ => φ (c μ)) fun l => φ (x l) := by
  simp only [finite_of_separating_valuations, map_sum, map_mul, apply_ite φ, map_prod, map_pow, map_zero]
theorem base_change_evaluation [Field A] [CommRing B] [Algebra A B] (c : (Fin (M + 1) → Fin (e + 1)) → A) (x : Fin (M + 1) → B) :
    aeval x (C.exists_homogeneous_of_bounded_polynomial c) = finite_of_separating_valuations (fun μ => algebraMap A B (c μ)) x := by
  simp only [C.exists_homogeneous_of_bounded_polynomial, finite_of_separating_valuations, AlgebraicCoordinates_1.exi_136, map_sum, map_smul, Algebra.smul_def, apply_ite (aeval x), map_prod, map_pow, map_zero, aeval_X,
    map_mul, AlgHom.commutes]
theorem homogeneous_of_coeff_family [Field A] (c : (Fin (M + 1) → Fin (e + 1)) → A) : (C.exists_homogeneous_of_bounded_polynomial c).IsHomogeneous e :=
  (homogeneousSubmodule _ A e).sum_mem fun μ _ => (homogeneousSubmodule _ A e).smul_mem _ (AlgebraicCoordinates_1.homogeneous_of_evaluation_scheme μ)
theorem valuation_le_sup_coordinate_pow [Field A] (O : ValuationSubring A) {c : (Fin (M + 1) → Fin (e + 1)) → A} (h : ∀ μ, c μ ∈ O) (x : Fin (M + 1) → A) :
    O.valuation (finite_of_separating_valuations c x) ≤ sup_coordinate_valuation O x ^ e := O.valuation.map_sum_le fun μ _ => by
  rw [map_mul]
  refine (mul_le_of_le_one_left' ((O.valuation_le_one_iff _).2 (h μ))).trans ?_
  split_ifs with q
  · rw [map_prod]
    exact (prod_le_prod fun l _ => (map_pow _ _ _).trans_le (pow_le_pow_left' (RationalUltrascale.valuation_le_sup_coordinate O x l) _)).trans_eq
      ((prod_pow_eq_pow_sum _ _ _).trans (congrArg _ q))
  · exact (map_zero _).trans_le zero_le
theorem exists_sup_coordinate_valuation [Field A] {ι : Type} [Fintype ι] [Nonempty ι] (O : ValuationSubring A) (x : ι → A) : ∃ i, sup_coordinate_valuation O x = O.valuation (x i) :=
  (exists_mem_eq_sup univ univ_nonempty fun i => O.valuation (x i)).imp fun _ h => h.2

section
variable {σ τ τ' : Type} [Fintype τ] [Fintype τ'] {j m : ℕ} {P Q : MvPolynomial σ ℤ}
def SeparatingRingProjections (j m : ℕ) (P : MvPolynomial σ ℤ) : Prop := Bounded_1 (T j m) P
theorem period_uniformization_trans {a b : ℕ} (p : a ≤ T j m) (q : b ≤ T j m) : a + b ≤ T (j + 1) m := flat_local_transfer_1 1 j ((Le.measure_singleton_eq_zero p).add (Le.measure_singleton_eq_zero q))
theorem tensor_sum_mem_of_mul_left {a b : ℕ} (p : a ≤ T j m) (q : b ≤ T j m) : a * b ≤ T (j + 1) m := flat_local_transfer_1 1 j ((Le.measure_singleton_eq_zero p).mul (Le.measure_singleton_eq_zero q))
theorem pow_le_double_pow {a b : ℕ} (p : a ≤ T j m) (q : b ≤ T j m) : a ^ b ≤ T (j + 2) m := flat_local_transfer_1 2 j ((Le.measure_singleton_eq_zero p).pow (Le.measure_singleton_eq_zero q))
theorem adjoint_relation_of_comparison {a : ℕ} (h : a ≤ m + 65536 := by omega) : a ≤ T j m := h.trans (term_le_fibre_bound j _)
theorem SeparatingRingProjections.up {i : ℕ} (p : SeparatingRingProjections j m P) (h : j ≤ i := by omega) : SeparatingRingProjections i m P := bounded_mono_3 (transform_mono h le_rfl) p
theorem separating_ring_projections_var (i : σ) : SeparatingRingProjections j m (X i) := bounded_mono_3 adjoint_relation_of_comparison (bounded_one_mv_polynomial_variable i)
theorem column_eq_mul_single : SeparatingRingProjections j m (1 : MvPolynomial σ ℤ) := bounded_mono_3 zero_le bounded_one_1
theorem SeparatingRingProjections.mul (p : SeparatingRingProjections j m P) (q : SeparatingRingProjections j m Q) : SeparatingRingProjections (j + 1) m (P * Q) := bounded_mono_3 (period_uniformization_trans le_rfl le_rfl) (bounded_mul_add_bounds p q)
theorem SeparatingRingProjections.fg_adjoin_and_is_transcendence_basis (p : SeparatingRingProjections j m P) (q : SeparatingRingProjections j m Q) : SeparatingRingProjections (j + 1) m (P - Q) := bounded_mono_3 (period_uniformization_trans le_rfl adjoint_relation_of_comparison) (bounded_sub_succ p q)
theorem SeparatingRingProjections.pow (p : SeparatingRingProjections j m P) {n : ℕ} (h : n ≤ T j m) : SeparatingRingProjections (j + 1) m (P ^ n) := bounded_mono_3 (tensor_sum_mem_of_mul_left h le_rfl) (bounded_pow_of_bounded p n)
theorem separating_sum {f : τ → MvPolynomial σ ℤ} (h : Fintype.card τ ≤ T j m) (p : ∀ i, SeparatingRingProjections j m (f i)) : SeparatingRingProjections (j + 1) m (∑ i, f i) :=
  bounded_mono_3 (period_uniformization_trans le_rfl h) (bounded_sum_and_prod_3 p).1
theorem separating_prod {f : τ → MvPolynomial σ ℤ} (h : Fintype.card τ ≤ T j m) (p : ∀ i, SeparatingRingProjections j m (f i)) : SeparatingRingProjections (j + 1) m (∏ i, f i) :=
  bounded_mono_3 (tensor_sum_mem_of_mul_left h le_rfl) (bounded_sum_and_prod_3 p).2
theorem separating_projections_det [DecidableEq τ] {f : τ → τ → MvPolynomial σ ℤ} (h : Fintype.card τ ≤ T j m) (p : ∀ i l, SeparatingRingProjections j m (f i l)) :
    SeparatingRingProjections (j + 2) m (Matrix.of f).det := bounded_mono_3 (tensor_sum_mem_of_mul_left (box_integer_coordinates h) (period_uniformization_trans le_rfl h)) (bounded_det p)
theorem exists_least_finite_coeff_set {n : ℕ} (h : n ≤ m + 65536 := by omega) : Fintype.card (Fin n) ≤ T j m := (Fintype.card_fin n).trans_le (adjoint_relation_of_comparison h)
theorem card_fun_le_shifted_bound [DecidableEq τ] (p : Fintype.card τ ≤ T j m) (q : Fintype.card τ' ≤ T j m) : Fintype.card (τ → τ') ≤ T (j + 2) m :=
  Fintype.card_fun.trans_le (pow_le_double_pow q p)
theorem card_prod_le_succ (p : Fintype.card τ ≤ T j m) (q : Fintype.card τ' ≤ T j m) : Fintype.card (τ × τ') ≤ T (j + 1) m :=
  (Fintype.card_prod _ _).trans_le (tensor_sum_mem_of_mul_left p q)
theorem sum_sub_add_eq_card_mul (p : Fintype.card τ ≤ T j m) (q : Fintype.card τ' ≤ T j m) : Fintype.card (τ ⊕ τ') ≤ T (j + 1) m :=
  Fintype.card_sum.trans_le (period_uniformization_trans p q)
theorem normalized_inverse_option (p : Fintype.card τ ≤ T j m) : Fintype.card (Option τ) ≤ T (j + 1) m := Fintype.card_option.trans_le (period_uniformization_trans p adjoint_relation_of_comparison)
theorem card_sigma_fin_two_le {ρ : Fin 2 → Type} [∀ a, Fintype (ρ a)] (p : ∀ a, Fintype.card (ρ a) ≤ T j m) : Fintype.card (Σ a, ρ a) ≤ T (j + 1) m :=
  (Fintype.card_sigma.trans (Fin.sum_univ_two _)).trans_le (period_uniformization_trans (p 0) (p 1))
theorem separating_projections_step (h : M ≤ m) (h' : e ≤ m + 9) {c : (Fin (M + 1) → Fin (e + 1)) → MvPolynomial σ ℤ} {x : Fin (M + 1) → MvPolynomial σ ℤ}
    (p : ∀ μ, SeparatingRingProjections j m (c μ)) (q : ∀ l, SeparatingRingProjections j m (x l)) : SeparatingRingProjections (j + 4) m (finite_of_separating_valuations c x) := separating_sum (card_fun_le_shifted_bound (j := j + 1) exists_least_finite_coeff_set exists_least_finite_coeff_set) fun μ =>
  SeparatingRingProjections.mul (j := j + 2) (p μ).up (by
    split_ifs
    exacts [separating_prod exists_least_finite_coeff_set fun l => (q l).pow (adjoint_relation_of_comparison (by have := (μ l).2; omega)), eq_zero_of_derivation_relation])
end

theorem affine_height_outer_product_le {ι ι' : Type} [Fintype ι] [Fintype ι'] (x : ι → base_field) (y : ι' → base_field) :
    affineHeight_1 (fun p : ι × ι' => x p.1 * y p.2) ≤ affineHeight_1 x + affineHeight_1 y := by
  by_cases h : x = 0 ∨ y = 0
  · rw [show (fun p : ι × ι' => x p.1 * y p.2) = fun _ => 0 from funext fun p => by rcases h with rfl | rfl <;> simp, affine_height_const]
    exact add_nonneg (affine_height_nonneg_2 _) (affine_height_nonneg_2 _)
  · exact (affine_height_tensor (not_or.1 h).1 (not_or.1 h).2).le
theorem affine_height_prod_le_sum {ι : Type} [Fintype ι] (d : ℕ) (v : Fin d → ι → base_field) : affineHeight_1 (fun J : Fin d → ι => ∏ s, v s (J s)) ≤ ∑ s, affineHeight_1 (v s) := by
  induction d with
  | zero => exact ((congrArg affineHeight_1 (funext fun J => Fin.prod_univ_zero _)).trans (affine_height_const 1)).trans_le (Fin.sum_univ_zero _).ge
  | succ d ih =>
    rw [show (fun J : Fin (d + 1) → ι => ∏ s, v s (J s)) = (fun p : ι × (Fin d → ι) => v 0 p.1 * ∏ s : Fin d, v s.succ (p.2 s)) ∘
      fun J => (J 0, fun s => J s.succ) from funext fun J => Fin.prod_univ_succ _, Fin.sum_univ_succ]
    exact (EmbeddingParameters.affine_height_comp_le _ _).trans ((affine_height_outer_product_le (v 0) fun J : Fin d → ι => ∏ s : Fin d, v s.succ (J s)).trans
      (add_le_add le_rfl (ih fun s => v s.succ)))
theorem affine_height_le_sum_pair_heights {d : ℕ} (b : Fin d → base_field) : affineHeight_1 (fun o : Option (Fin d) => o.elim 1 b) ≤ ∑ s, affineHeight_1 ![1, b s] := by
  refine le_trans (le_of_eq (congrArg affineHeight_1 (funext fun o => ?_))) ((EmbeddingParameters.affine_height_comp_le _ fun (o : Option (Fin d)) s =>
    if o = some s then 1 else 0).trans (affine_height_prod_le_sum d fun s => ![1, b s]))
  cases o <;> simp [apply_ite (Matrix.vecCons (1 : base_field) _)]
theorem affine_height_smul_le {ι : Type} [Fintype ι] (t : base_field) (x : ι → base_field) : affineHeight_1 (t • x) ≤ affineHeight_1 x := by
  rcases eq_or_ne t 0 with rfl | h
  exacts [(congrArg affineHeight_1 (zero_smul _ _)).trans_le ((affine_height_const 0).trans_le (affine_height_nonneg_2 x)), (affine_height_smul x h).le]

variable {κ δ k j G m : ℕ} {U : ℝ} {D : OrthogonalMatrixSplitting M κ δ} (R : SplittingSizeWitness D k j G U)
theorem exists_normalized_projective_vector {x : number_field_coordinates M} (h : x ∈ D.P G) {l} (z : x l ≠ 0) : ∃ y : Fin (M + 1) → matrix_index_space, y l = 1 ∧ (fun l => (y l : base_field)) ∈ D.P G ∧
    x = x l • fun l => (y l : base_field) := by
  choose q hq using h.2.2.1
  have e : (fun i => ((q i / q l : matrix_index_space) : base_field)) = (x l)⁻¹ • x := funext fun i => by
    rw [Pi.smul_apply, hq i, hq l, smul_eq_mul, ← div_eq_inv_mul]; rfl
  refine ⟨fun i => q i / q l, div_self fun c => z (by rw [hq, c]; rfl), ⟨e ▸ smul_ne_zero (inv_ne_zero z) h.1,
    e ▸ coordinate_valuation_1.ideal_le_annihilator_smul D.hom h.2.1 _, fun i => ⟨_, rfl⟩, ?_⟩, by rw [e, smul_inv_smul₀ z]⟩
  rw [e]
  exact D.even_height_inequalities_smul (inv_ne_zero z) h.2.2.2
theorem iterate_map_commutes [CommRing A] [CommRing B] (φ : A →+* B) (b : Fin R.s → A) (ν : ℕ) (x : Fin (M + 1) → A) :
    φ ∘ (fun x l => finite_of_separating_valuations (b ∘ R.f l) x)^[ν] x = (fun x l => finite_of_separating_valuations ((φ ∘ b) ∘ R.f l) x)^[ν] (φ ∘ x) :=
  ν.rec rfl fun ν i => by
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ← i]
    exact funext fun _ => map_separating_valuation_expression φ _ _
theorem map_optional_place_transition [CommRing A] [CommRing B] (φ : A →+* B) (w ν : ℕ) (v : Fin R.s ⊕ Fin m × Fin (M + 1) → A) (o) :
    φ (optional_place_transition R w ν v o) = optional_place_transition R w ν (φ ∘ v) o := by
  simp only [optional_place_transition, map_mul, map_pow, map_prod]
  exact congrArg₂ _ (congrArg (· ^ _) (o.1.rec (map_one φ) fun _ => rfl)) (prod_congr rfl fun i _ =>
    congrArg (· ^ w) (congrFun (iterate_map_commutes R φ (v ∘ .inl) ν _) _))
theorem aeval_relation_at_coordinates [CommRing A] [Algebra ℤ A] (w ν : ℕ) (v : Fin R.s ⊕ Fin m × Fin (M + 1) → A) (o) : aeval (R := ℤ) v (optional_place_transition R w ν X o) = optional_place_transition R w ν v o :=
  (map_optional_place_transition R (aeval v : MvPolynomial _ ℤ →ₐ[ℤ] A).toRingHom w ν X o).trans (congrArg (optional_place_transition R w ν · o) (funext (aeval_X v)))
attribute [local irreducible] SeparatingRingProjections finite_of_separating_valuations in
theorem separating_projections_transition {n w ν : ℕ} (h : M + δ ≤ n) (h' : R.s ≤ n) (q : m ≤ n) (q' : ν ≤ n) (hw : w ≤ T 3 n) (o) :
    SeparatingRingProjections (4 * ν + 7) n (optional_place_transition R (m := m) w ν X o) := by
  obtain ⟨v, e, p⟩ : ∃ v : Fin R.s ⊕ Fin m × Fin (M + 1) → MvPolynomial _ ℤ, X = v ∧ ∀ a l, SeparatingRingProjections a n (v l) := ⟨X, rfl, fun _ => separating_ring_projections_var⟩
  have shifted_commutator_sandwich_eq_zero : ∀ ν i l, SeparatingRingProjections (4 * ν + 3) n ((fun x l => finite_of_separating_valuations (v ∘ .inl ∘ R.f l) x)^[ν] (fun l => v (.inr (i, l))) l) := fun ν i => by
    induction ν with
    | zero => exact fun _ => p _ _
    | succ ν ih =>
      intro l
      rw [Function.iterate_succ_apply']
      exact (separating_projections_step (c := v ∘ .inl ∘ R.f l) (by omega) (by omega) (fun _ => p _ _) ih).up
  have mul_106 : SeparatingRingProjections 3 n (o.1.elim 1 (v ∘ .inl)) := by
    cases o.1
    exacts [column_eq_mul_single, p _ _]
  have ad_mul_vec_eq_inclusion_mul_ad_mul_projection : (R.s + 1) * δ ^ ν ≤ T 3 n := tensor_sum_mem_of_mul_left (j := 2) adjoint_relation_of_comparison (pow_le_double_pow (j := 0) adjoint_relation_of_comparison adjoint_relation_of_comparison)
  have scaled_product_le_scaled_sq := separating_prod (τ := Fin m) exists_least_finite_coeff_set fun i => (shifted_commutator_sandwich_eq_zero ν i (o.2 i)).pow (box_integer_coordinates hw)
  rw [e, optional_place_transition]
  exact (((mul_106.pow ad_mul_vec_eq_inclusion_mul_ad_mul_projection).up (i := 4 * ν + 3 + 1 + 1)).mul scaled_product_le_scaled_sq).up
theorem sup_coordinate_valuation_prod_bound [Field A] (O : ValuationSubring A) (w ν : ℕ) (v : Fin R.s ⊕ Fin m × Fin (M + 1) → A) : sup_coordinate_valuation O (optional_place_transition R w ν v) =
    max 1 (sup_coordinate_valuation O (v ∘ .inl)) ^ ((R.s + 1) * δ ^ ν) * ∏ i, sup_coordinate_valuation O ((fun x l => finite_of_separating_valuations (v ∘ .inl ∘ R.f l) x)^[ν] fun l => v (.inr (i, l))) ^ w := by
  rw [← finite_place_chordal_distance_properties.sup_valuation_option]
  obtain ⟨o, p⟩ := exists_sup_coordinate_valuation O fun o : Option (Fin R.s) => o.elim 1 (v ∘ .inl)
  choose J q using fun i => exists_sup_coordinate_valuation O ((fun x l => finite_of_separating_valuations (v ∘ .inl ∘ R.f l) x)^[ν] fun l => v (.inr (i, l)))
  refine le_antisymm (Finset.sup_le fun u _ => ?_) (le_trans (le_of_eq ?_) (RationalUltrascale.valuation_le_sup_coordinate O _ (o, J))) <;>
    simp only [optional_place_transition, map_mul, map_pow, map_prod]
  · exact mul_le_mul' (pow_le_pow_left' (RationalUltrascale.valuation_le_sup_coordinate O (fun o : Option (Fin R.s) => o.elim 1 (v ∘ .inl)) u.1) _)
      (prod_le_prod fun i _ => pow_le_pow_left' (RationalUltrascale.valuation_le_sup_coordinate O _ _) _)
  · rw [p, prod_congr rfl fun i _ => congrArg (· ^ w) (q i)]
theorem iterate_eq_smul {k' G' : ℕ} (ok : D.AffineRelationSystem k' G') {x : number_field_coordinates M} (ν : ℕ) : ∀ n, x ∈ D.P (δ ^ ν * n) → ∃ c : base_field, ∃ y ∈ D.P n,
    (fun x l => finite_of_separating_valuations ((fun i => (R.b i : base_field)) ∘ R.f l) x)^[ν] x = c • y := by
  obtain ⟨a, -, sp⟩ := R.sp
  refine ν.rec (fun n h => ⟨1, x, D.dist_le_of_approximates_linear (by simp) h, (one_smul _ _).symm⟩) fun ν ih n h => ?_
  obtain ⟨c, y, p, e⟩ := ih (δ * n) (by rwa [← mul_assoc, ← pow_succ])
  obtain ⟨t, q⟩ := ok.next p
  refine ⟨a * c ^ δ * t⁻¹, _, q, ?_⟩
  rw [Function.iterate_succ_apply', e, smul_smul, inv_mul_cancel_right₀ fun z => q.1 (by rw [z, zero_smul]), mul_smul,
    ← coordinate_valuation_1.eval_homogeneous_smul D.induced_element_map]
  refine funext fun l => ?_
  have := RingHom.mem_ker.1 (coordinate_valuation_1.ideal_le_annihilator_smul D.hom p.2.1 c (sp l).1)
  rw [map_sub, map_mul, aeval_C, sub_eq_zero, base_change_evaluation] at this
  exact this
theorem cont_diff_and_polynomial_of_linear_generators {k' G' : ℕ} (ok : D.AffineRelationSystem k' G') {z : Fin (M + 1) → matrix_index_space} (h : (fun l => (z l : base_field)) ∈ D.P m) (O : ValuationSubring matrix_index_space)
    (hb : ∀ l, R.b l ∈ O) (ν : ℕ) : sup_coordinate_valuation O ((fun x l => finite_of_separating_valuations (R.b ∘ R.f l) x)^[ν] z) = sup_coordinate_valuation O z ^ δ ^ ν := by
  refine ν.rec (pow_one _).symm fun ν ih => ?_
  obtain ⟨c, y, p, e⟩ := iterate_eq_smul R ok ν 0 (D.dist_le_of_approximates_linear m.zero_le h)
  replace e := (iterate_map_commutes R (algebraMap matrix_index_space base_field) R.b ν z).trans e
  rw [Function.iterate_succ_apply', pow_succ, pow_mul, ← ih]
  generalize (fun x l => finite_of_separating_valuations (R.b ∘ R.f l) x)^[ν] z = u at e
  refine le_antisymm (Finset.sup_le fun l _ => valuation_le_sup_coordinate_pow O (fun _ => hb _) u) ?_
  obtain ⟨i, q⟩ := exists_sup_coordinate_valuation O u
  have := RingHom.mem_ker.1 ((e ▸ coordinate_valuation_1.ideal_le_annihilator_smul D.hom p.2.1 c) (R.sp.choose_spec.2 i).2)
  simp only [map_sub, map_sum, map_mul, map_pow, aeval_X, base_change_evaluation, sub_eq_zero] at this
  replace : u i ^ (R.t + δ) = ∑ l, finite_of_separating_valuations (R.b ∘ R.c i l) u * finite_of_separating_valuations (R.b ∘ R.f l) u := (algebraMap matrix_index_space base_field).injective (by
    simp only [map_sum, map_mul, map_pow, map_separating_valuation_expression]; exact this)
  rcases eq_or_ne (sup_coordinate_valuation O u) 0 with c | c
  · rw [c, zero_pow (by have := D.two; omega)]; exact zero_le
  refine le_of_mul_le_mul_left ?_ (pow_pos (zero_lt_iff.2 c) R.t)
  refine ((pow_add _ _ _).symm.trans ((congrArg (· ^ _) q).trans ((map_pow _ _ _).symm.trans (congrArg _ this)))).trans_le
    (O.valuation.map_sum_le fun l _ => (map_mul _ _ _).trans_le (mul_le_mul' (valuation_le_sup_coordinate_pow O (fun _ => hb _) u) ?_))
  exact RationalUltrascale.valuation_le_sup_coordinate O (fun l => finite_of_separating_valuations (R.b ∘ R.f l) u) l

end
end AlgebraicCoordinates.P
