import P.AffineRelationSystem_M41489
import P.ExistsThetaMemMulWithSmulIdentity_M45782
import P.EventuallyReduceMulSpanPow_M89954
import P.ExistsBoundedCounterexampleCondition_M43479
set_option autoImplicit false

namespace ValuedPolynomialAlgebra.M.P
end ValuedPolynomialAlgebra.M.P
namespace AlgebraicCoordinates.M.P
open ValuedPolynomialAlgebra ValuedPolynomialAlgebra.M.P
variable [lie_coordinate_transform]
open MvPolynomial IntermediateField ValuedFieldExtensions_6 ValuedFieldExtensions_3 ArithmeticPolynomials_5 w_arith.V.EffectiveForm_1 ArithmeticPolynomials_5.B.Z AlgebraicCoordinates.M.K
open ArithmeticPolynomials_5.C (exists_homogeneous_of_bounded_polynomial)
noncomputable section
attribute [local irreducible] ArithmeticPolynomials_5.exists_ring_maps_with_nilpotent_images
variable {K L F R A τ τ' : Type} [Field K] [Field L] [Field F] [CommRing R] [CommRing A] {N d g : ℕ}

def det_rename_update_eq_update_row (u : determinant_product_equations (N + 1) d → R) : OrthogonalTripotentDecomposition N R := ∑ μ : determinant_product_equations (N + 1) d with ∑ i, (μ i : ℕ) = d, monomial (exists_local_analytic_test μ).tail (u μ)
theorem homogeneous_det_eq_row_update (u : determinant_product_equations (N + 1) d → K) : is_homogeneous_det_1 (exists_homogeneous_of_bounded_polynomial u) = det_rename_update_eq_update_row u := homogeneous_monomial_tail_sum u
theorem map_row_update_polynomial (φ : R →+* A) (u : determinant_product_equations (N + 1) d → R) : MvPolynomial.map φ (det_rename_update_eq_update_row u) = det_rename_update_eq_update_row (φ ∘ u) := by
  simp only [det_rename_update_eq_update_row, map_sum, map_monomial, Function.comp]
theorem coeff_row_update_polynomial (u : determinant_product_equations (N + 1) d → R) {μ : determinant_product_equations (N + 1) d} (e : ∑ i, (μ i : ℕ) = d) : (det_rename_update_eq_update_row u).coeff (exists_local_analytic_test μ).tail = u μ :=
  coeff_sum_monomial_of_injective_1 _ (fun μ : determinant_product_equations (N + 1) d => (exists_local_analytic_test μ).tail) u tail_injective_on_fixed_degree (Finset.mem_filter.2 ⟨Finset.mem_univ _, e⟩)
theorem aeval_det_update [Algebra R A] (u : determinant_product_equations (N + 1) d → R) (w : Fin (N + 1) → A) : aeval w (det_rename_update_eq_update_row u) = eval w (det_rename_update_eq_update_row (algebraMap R A ∘ u)) := by
  rw [← map_row_update_polynomial, eval_map, aeval_def]
def up (a : determinant_product_equations (N + 1) d → τ) (b : Fin (N + 1) → τ) : MvPolynomial τ ℤ :=
  ∑ μ : determinant_product_equations (N + 1) d with ∑ i, (μ i : ℕ) = d, X (a μ) * ∏ i, X (b i) ^ (μ i.succ : ℕ)
theorem aeval_up_1 (v : τ → A) (a : determinant_product_equations (N + 1) d → τ) (b : Fin (N + 1) → τ) : aeval v (up a b) = eval (v ∘ b) (det_rename_update_eq_update_row (v ∘ a)) := by
  simp only [up, det_rename_update_eq_update_row, map_sum, eval_monomial, map_mul, map_prod, map_pow, aeval_X]
  exact Finset.sum_congr rfl fun μ _ => by rw [Finsupp.prod_fintype _ _ fun _ => pow_zero _]; rfl
theorem padic_conjugate_estimate (a : determinant_product_equations (N + 1) d → τ) (b : Fin (N + 1) → τ) (h : N ≤ g) (h' : d ≤ g) : Bounded_1 (T 5 g) (up a b) := by
  refine bounded_mv_polynomial_mono ((block_diagonal_adjoint τ _ _ 0 0 0).2.2.2.2.2.2.2.2.2.2.2.2.1 _ _ fun μ _ => matrix_bound_mul_1 (variable_degree_and_coeff_sum_le _) ((block_diagonal_adjoint τ _ d 0 0 0).2.2.2.2.2.2.2.2.2.2.2.2.1 _ _ fun i _ =>
    bounded_mv_polynomial_mono ((block_diagonal_adjoint τ τ 1 0 _ 0).2.2.2.2.2.2.2.1 (variable_degree_and_coeff_sum_le (b i)) _) ((mul_one _).trans_le (μ i.succ).is_le)).2).1 ?_
  have x : ∀ {j a}, a ≤ g → Le j (T 0 g) a := fun l => .measure_singleton_eq_zero (l.trans (le_iterate 0 g))
  refine flat_local_transfer_1 4 0 (.add (.add .exists_exponential_counting_parameters (.mul (.hei_100 (Finset.card_fin _).le (.add (x h) .exists_exponential_counting_parameters)) (x h'))) (.hei_100 ((Finset.card_filter_le _ _).trans_eq ?_)
    (.pow (b := N + 2) (.add (x h') (b := 1) .exists_exponential_counting_parameters) (.add (x h) .exists_exponential_counting_parameters))))
  simp
theorem valuation_eval_degree_bound {v : τ → L} {v' : τ → F} (h : Specialises_1 v v') {x : τ' → L} {x' : τ' → F} (q : ∀ i, ∃ p q : MvPolynomial τ ℤ,
    aeval v' q ≠ 0 ∧ aeval v q * x i = aeval v p ∧ aeval v' q * x' i = aeval v' p) : Specialises_1 x x' := fun f e => by
  obtain ⟨p, q, n, a, b⟩ : ∃ p q : MvPolynomial τ ℤ, aeval v' q ≠ 0 ∧ aeval v q * aeval x f = aeval v p ∧ aeval v' q * aeval x' f = aeval v' p := by
    clear e
    induction f using MvPolynomial.induction_on with
    | C a => exact ⟨C a, 1, by simp, by simp, by simp⟩
    | add f f' a b =>
      obtain ⟨p, q, n, a1, a2⟩ := a
      obtain ⟨p', q', n', evr_100, blm_100⟩ := b
      exact ⟨p * q' + p' * q, q * q', by simp [n, n'], by simp only [map_add, map_mul, ← a1, ← evr_100]; ring,
        by simp only [map_add, map_mul, ← a2, ← blm_100]; ring⟩
    | mul_X f i a =>
      obtain ⟨p', q', n', evr_100, blm_100⟩ := q i
      obtain ⟨p, q, n, a1, a2⟩ := a
      exact ⟨p * p', q * q', by simp [n, n'], by simp only [map_mul, aeval_X, ← a1, ← evr_100]; ring, by simp only [map_mul, aeval_X, ← a2, ← blm_100]; ring⟩
  rw [e, mul_zero] at a
  exact (mul_eq_zero.1 (b.trans (h p a.symm))).resolve_left n
theorem polynomial_eval_congr_mod_maximal (ψ : MvPolynomial τ ℤ →+* A) (x : τ' → A) (f : MvPolynomial (τ' ⊕ τ) ℤ) :
    eval₂ ψ x (sumAlgEquiv ℤ τ' τ f) = aeval (Sum.elim x fun t => ψ (X t)) f := by
  induction f using MvPolynomial.induction_on with
  | C a => simp [← coe_eval₂Hom]
  | add p q a b => rw [map_add, eval₂_add, a, b, map_add]
  | mul_X p i a => rw [map_mul, eval₂_mul, a, map_mul]; rcases i with i | i <;> simp
theorem specializes_of_normalized_monomials [Algebra K L] {v : τ → K} {v' : τ → F} (h : Specialises_1 v v') (u : determinant_product_equations (N + 1) d → τ) {μ : determinant_product_equations (N + 1) d} (e : ∑ i, (μ i : ℕ) = d)
    (o : v (u μ) = 1) {w : Fin (N + 1) → L} {w' : Fin (N + 1) → F} (G : ∀ P : OrthogonalTripotentDecomposition N K, aeval w P = 0 → det_rename_update_eq_update_row (v ∘ u) ∣ P)
    (z : eval w' (det_rename_update_eq_update_row (v' ∘ u)) = 0) : Specialises_1 (Sum.elim w (algebraMap K L ∘ v)) (Sum.elim w' v') := fun f q => by
  let ε : MvPolynomial τ ℤ →+* K := (aeval v : _ →ₐ[ℤ] K).toRingHom
  let π := Ideal.Quotient.mk (RingHom.ker ε)
  let φ : _ →+* F := Ideal.Quotient.lift (RingHom.ker ε) (aeval v' : _ →ₐ[ℤ] F).toRingHom h
  have a : ∀ t, ε.kerLift (π (X t)) = v t := fun t => aeval_X v t
  have b : ∀ t, φ (π (X t)) = v' t := fun t => aeval_X v' t
  obtain ⟨Q, c⟩ := homogeneous_polynomial_identity _ K ε.kerLift N (det_rename_update_eq_update_row fun m => π (X (u m))) (MvPolynomial.map π (sumAlgEquiv ℤ _ _ f)) _ ε.kerLift_injective
    ((coeff_row_update_polynomial _ e).trans (ε.kerLift_injective (by rw [a, o, map_one]))) (by
      rw [map_row_update_polynomial, show ε.kerLift ∘ (fun m => π (X (u m))) = v ∘ u from funext fun m => a _]
      refine G _ ?_
      rw [aeval_def, eval₂_map, eval₂_map, polynomial_eval_congr_mod_maximal, ← q]
      exact congrArg (fun t => aeval (Sum.elim w t) f) (funext fun t => congrArg (algebraMap K L) (a t)))
  have := congrArg (eval₂ φ w') c
  rw [eval₂_map, polynomial_eval_congr_mod_maximal, eval₂_mul, ← eval_map, map_row_update_polynomial, show φ ∘ (fun m => π (X (u m))) = v' ∘ u from funext fun m => b _, z, zero_mul] at this
  exact (congrArg (fun t => aeval (Sum.elim w' t) f) (funext b)).symm.trans this
theorem exists_double_option_extension (a b : τ') (f : τ → τ') : ∃ Y : Option (Option τ) → τ', Y none = a ∧ Y (some none) = b ∧ ∀ l, Y (some (some l)) = f l :=
  ⟨fun o => o.elim a fun o => o.elim b f, rfl, rfl, fun _ => rfl⟩
variable [Algebra K L]
theorem independent_over_closure_of_disjoint {c : τ → L} (i : AlgebraicIndependent K c) (s : Set τ) {f : τ' → τ} (j : f.Injective) (h : ∀ a, f a ∉ s) :
    AlgebraicIndependent (algebraicClosure (adjoin K (c '' s)) L) (c ∘ f) :=
  (IntermediateField.algebraicIndependent_adjoin_iff.2 ((i.adjoin_of_disjoint (s := s) (t := sᶜ) disjoint_compl_right).comp
    (fun a => ⟨f a, h a⟩) fun _ _ e => j (congrArg Subtype.val e))).algebraicClosure
theorem coordinate_derivative_of_simple_root [IsAlgClosed L] {y : Fin N → L} (i : AlgebraicIndependent K y) (u : determinant_product_equations (N + 1) d → K) {μ : determinant_product_equations (N + 1) d}
    (e : ∑ i, (μ i : ℕ) = d) (p : (μ 1 : ℕ) ≠ 0) (o : u μ = 1) : ∃ θ, aeval (Fin.cons θ y : Fin (N + 1) → L) (det_rename_update_eq_update_row u) = 0 := by
  obtain ⟨θ, h⟩ := IsAlgClosed.exists_eval₂_eq_zero_of_injective (aeval y : _ →ₐ[K] L).toRingHom i (finSuccEquiv K N (det_rename_update_eq_update_row u)) fun z => by
    have := finSuccEquiv_coeff_coeff (exists_local_analytic_test μ).tail.tail (det_rename_update_eq_update_row u) ((exists_local_analytic_test μ).tail 0)
    rw [Finsupp.cons_tail, coeff_row_update_polynomial _ e, o, Polynomial.coeff_eq_zero_of_degree_lt (z ▸ Nat.cast_pos.2 (Nat.pos_of_ne_zero p))] at this
    exact zero_ne_one this
  exact ⟨θ, (eval_eq_sum_bounded_exponents _ _).symm.trans h⟩
theorem transcendence_under_algebraic_extension (K ι : Type) [Field K] : ∃ (L : Type) (_ : Field L) (_ : IsAlgClosed L) (_ : Algebra K L) (y : ι → L), IsTranscendenceBasis K y :=
  have := IsLocalization.isAlgebraic (FractionRing (MvPolynomial ι K)) (nonZeroDivisors (MvPolynomial ι K))
  ⟨AlgebraicClosure (FractionRing (MvPolynomial ι K)), _, inferInstance, _, _,
    ((IsTranscendenceBasis.mvPolynomial ι K).algebraMap_comp (A := FractionRing (MvPolynomial ι K))).algebraMap_comp⟩
variable [CharZero L]
theorem is_algebraic_of_integral_generators [Finite τ] {y : τ → L} (i : AlgebraicIndependent ℚ y) {x : L} (h : Alg_102 g y x) (m : ∀ t, ∃ a, algebraMap K L a = y t) :
    IsAlgebraic K x := by
  choose a m using m
  obtain rfl : y = algebraMap K L ∘ a := (funext m).symm
  obtain ⟨H, n, -, e⟩ := h
  refine ⟨(optionEquivLeft ℤ τ H).map (aeval a : _ →ₐ[ℤ] K).toRingHom, fun z => lead i n ?_, ?_⟩
  · rw [← polynomial_intertwine_of_linear, map_eq_zero]
    exact (Polynomial.coeff_map _ _).symm.trans (by rw [z]; rfl)
  · rw [Polynomial.aeval_def, Polynomial.eval₂_map, ← e, ← aeval_rename_option_1]
    exact congrArg (Polynomial.eval₂ · _ _) (RingHom.ext (polynomial_intertwine_of_linear _ a))
def differential_subsystem_condition (q N : ℕ) : Fin (N + 1) → Option (Fin q ⊕ Fin N) := Fin.cons none fun p => some (.inr p)
theorem exists_polynomial_relation_of_finrank_lt {s q : ℕ} {c : Option (Fin q ⊕ Fin N) → L} {b : Fin s → L} (i : AlgebraicIndependent ℚ c)
    (a : ∀ l, Alg_102 g (c ∘ fun t => some (.inl t)) (b l)) (u : determinant_product_equations (N + 1) d → Fin s) {μ : determinant_product_equations (N + 1) d} (e : ∑ i, (μ i : ℕ) = d)
    (z : eval (c ∘ differential_subsystem_condition q N) (det_rename_update_eq_update_row (b ∘ u)) = 0) : b (u μ) = 0 := by
  have m : ∀ l, b l ∈ algebraicClosure (adjoin ℚ (c '' Set.range fun t => some (.inl t))) L := fun l => mem_algebraicClosure_iff.2
    (is_algebraic_of_integral_generators (i.comp _ fun _ _ e => by simpa using e) (a l) fun t => ⟨⟨_, subset_adjoin _ _ ⟨_, ⟨t, rfl⟩, rfl⟩⟩, rfl⟩)
  have := algebraicIndependent_iff.1 (independent_over_closure_of_disjoint i (Set.range fun t => some (.inl t)) (f := differential_subsystem_condition q N) (Fin.cons_injective_iff.2 ⟨by simp, fun _ _ e => by
    simpa using e⟩) (Fin.cases (by simp [differential_subsystem_condition]) (by simp [differential_subsystem_condition]))) (det_rename_update_eq_update_row fun m' => ⟨b (u m'), m _⟩) ((aeval_det_update _ _).trans z)
  have o := coeff_row_update_polynomial (fun m' => (⟨b (u m'), m _⟩ : algebraicClosure _ L)) e
  rw [this] at o
  simpa using congrArg Subtype.val o.symm
theorem hom_100 {s q : ℕ} {β : Fin s → L} {S : Fin q → Fin s} (f : B.Inv_100 g (β ∘ S) β) (u : determinant_product_equations (N + 1) d → Fin s) {μ : determinant_product_equations (N + 1) d}
    (e : ∑ i, (μ i : ℕ) = d) (o : β (u μ) = 1) {w : Fin (N + 1) → L} (z : eval w (det_rename_update_eq_update_row (β ∘ u)) = 0) (h : N ≤ g) (h' : d ≤ g) :
    Alg_102 (T 11 g) (Sum.elim (β ∘ S) fun p : Fin N => w p.succ) (w 0) := by
  refine exceptional_mono_genus ?_ (flat_local_transfer_1 5 5 (C.integrality_bound_step (a := T 5 g) (.add (j := 0) (.measure_singleton_eq_zero le_rfl) .exists_exponential_counting_parameters)))
  choose H H0 finite_feature_condition lattice_hermite_polynomial using f.2.2
  have c := f.2.1
  have t := le_iterate 5 g
  have t' : 65536 ≤ T 5 g := contains_special_linear_growth 5 g
  have ub := padic_conjugate_estimate (τ := Option (Fin q ⊕ Fin N) ⊕ Fin s) (.inr ∘ u) (.inl ∘ differential_subsystem_condition q N) h h'
  generalize T 5 g = G at t t' ub
  let ρ : Fin s → Option (Fin q) → Option (Fin q ⊕ Fin N) ⊕ Fin s := fun l o => o.elim (.inr l) fun t => .inl (some (.inl t))
  have k : ∀ (A : Type) [Field A] (c : Option (Fin q ⊕ Fin N) → A) (b : Fin s → A) l, aeval (Sum.elim c b) (rename (ρ l) (H l)) =
      aeval (fun o : Option (Fin q) => o.elim (b l) (c ∘ fun t => some (.inl t))) (H l) :=
    fun _ _ _ _ l => (aeval_rename _ _ _).trans (congrArg (aeval · (H l)) (funext (by rintro (_ | _) <;> rfl)))
  obtain ⟨Y, mixed_anticommutator_eq_scaled_delta, y2, h_le_4472⟩ : ∃ Y : Option (Option (Fin s)) → MvPolynomial (Option (Fin q ⊕ Fin N) ⊕ Fin s) ℤ, Y none = X (.inr (u μ)) - 1 ∧
      Y (some none) = up (.inr ∘ u) (.inl ∘ differential_subsystem_condition q N) ∧ ∀ l, Y (some (some l)) = rename (ρ l) (H l) :=
    exists_double_option_extension _ _ _
  obtain ⟨m, m0, combine_algebra_blocks, mul_idempotent_both⟩ := B.rel _ _ _ G G Y (by omega) (by
      rintro (_ | _ | l)
      exacts [mixed_anticommutator_eq_scaled_delta ▸ bounded_mv_polynomial_mono (bounded_sub_of_same_bound (variable_degree_and_coeff_sum_le _) evr_100) (by omega), y2 ▸ ub, h_le_4472 l ▸ bounded_mv_polynomial_mono (bounded_mv_polynomial_rename (finite_feature_condition l) _) t]) (by
      rintro Ω _ _ c ⟨b, r⟩ i
      have := exists_polynomial_relation_of_finrank_lt i (fun l => ⟨H l, H0 l, finite_feature_condition l, by rw [← k, ← h_le_4472]; exact r _⟩) u e ((aeval_up_1 (Sum.elim c b) (.inr ∘ u) (.inl ∘ differential_subsystem_condition q N)).symm.trans (y2 ▸ r _))
      simpa [mixed_anticommutator_eq_scaled_delta, this] using r none)
  refine ⟨m, m0, combine_algebra_blocks, mul_idempotent_both L _ ⟨β, ?_⟩⟩
  rintro (_ | _ | l)
  · simp [mixed_anticommutator_eq_scaled_delta, o]
  · rw [y2, aeval_up_1]
    exact Eq.trans (congrArg (eval · _) (funext (Fin.cases rfl fun _ => rfl))) z
  · rw [h_le_4472, k]; exact lattice_hermite_polynomial l

end
end AlgebraicCoordinates.M.P
