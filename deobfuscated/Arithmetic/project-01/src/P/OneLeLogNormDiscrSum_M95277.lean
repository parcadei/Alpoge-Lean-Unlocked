import P.AffineRelationSystem_M41489
import P.PowerSeriesMapOfDerivations_M92084
import P.PolynomialExpressionBoundMapOfMonomial_M88187
import P.AntilinearPartEq_M73004
set_option autoImplicit false

namespace AlgebraicCoordinates.ArithmeticExtensions
open Matrix NumberField MvPolynomial ValuedFieldExtensions_6 E291425 ArithmeticPolynomials_5 Height Sum w_arith w_arith.V w_arith.V.EffectiveForm_1 w_arith.AllDegreesForm_1 w_arith.AllDegreesForm_1.height_bound_with_error ValuedPolynomialAlgebra.LocalPolynomialBounds
export ValuedPolynomialAlgebra.LocalPolynomialBounds (aev_100 exists_bounded_integral_polynomial eta_100 abs_le_one_of_is_integral bounded_rename_monomial_mul_var bounded_constant uniform_arithmetic_bounds bounded_aeval_int antilinear_part_eq)
open Fintype (card)
open Module (finrank)
open AlgebraicCoordinates_1 (lie_hom_of_commutator commutator_map_smul number_field_finrank_pos)
noncomputable section
attribute [local irreducible] T
theorem number_field_constant_nonneg_1 (F : Type) [Field F] [NumberField F] : 0 ≤ AlgebraicCoordinates_1.number_field_real_constant_1 F := Real.log_nonneg (by exact_mod_cast Int.one_le_abs (discr_ne_zero F))
theorem one_le_log_norm_discr_sum {F : Type} [Field F] [NumberField F] {Δ : ℝ} (h : finrank ℚ F + AlgebraicCoordinates_1.number_field_real_constant_1 F ≤ Δ) : 1 ≤ Δ :=
  (le_add_of_le_of_nonneg (Nat.one_le_cast.2 Module.finrank_pos) (number_field_constant_nonneg_1 F)).trans h
theorem van_200 : scalar_extension_hypothesis := fun E₀ _ _ j K g Δ d l h => by
  let A := j.toRatAlgHom.fieldRange
  let k : K.F →+* base_field := algebraMap K.F base_field
  have : FiniteDimensional ℚ A := (AlgEquiv.ofInjectiveField j.toRatAlgHom).toLinearEquiv.finiteDimensional
  have : FiniteDimensional ℚ k.toRatAlgHom.fieldRange := (AlgEquiv.ofInjectiveField k.toRatAlgHom).toLinearEquiv.finiteDimensional
  have : NumberField ↥(k.toRatAlgHom.fieldRange ⊔ A) := {}
  have m : ∀ a, k a ∈ k.toRatAlgHom.fieldRange ⊔ A := fun a => le_sup_left (b := A) ⟨a, rfl⟩
  have m' : ∀ a, j a ∈ k.toRatAlgHom.fieldRange ⊔ A := fun a => le_sup_right (b := A) ⟨a, rfl⟩
  letI : Algebra K.F ↥(k.toRatAlgHom.fieldRange ⊔ A) := (k.codRestrict _ m).toAlgebra
  obtain ⟨a, b⟩ := NumberFieldEmbeddings.height_comparison_of_local_bounds (K := K.F) (j.codRestrict _ m') (top_unique ((ana_100 k A fun _ => rfl).ge.trans (Submodule.span_mono (by
    rintro _ ⟨⟨_, a, rfl⟩, rfl⟩
    exact ⟨a, rfl⟩))))
  have G : ∀ j, Le j (T 0 g) g := fun _ => .measure_singleton_eq_zero (le_iterate 0 g)
  have c : g * g + g ≤ T 2 g := flat_local_transfer_1 2 0 (((G 0).mul (G 0)).add (G 1))
  exact ⟨⟨k.toRatAlgHom.fieldRange ⊔ A, inferInstance⟩, m', fun x hx => m ⟨x, hx⟩, (NumberFieldEmbeddings.polynomial_expression_bound_map_of_monomials a b d l (number_field_constant_nonneg_1 K.F) h).trans
    (mul_le_mul_of_nonneg_right (Nat.cast_le.2 c) (zero_le_one.trans (one_le_log_norm_discr_sum h)))⟩
theorem exists_bounded_integer_polynomial {F : Type} [Field F] [NumberField F] {g b N : ℕ} {a : F} (d : (minpoly ℚ a).natDegree ≤ g) (exi_122 : 0 < b) (i : IsIntegral ℤ (N * a))
    (h : ∀ v : InfinitePlace F, v (N * a) ≤ b) : ∃ P : Polynomial ℤ, P.natDegree ≤ g ∧ (∀ k, (P.coeff k).natAbs ≤ 2 ^ (b * g + g)) ∧
      Polynomial.aeval (N * a) P = 0 ∧ Polynomial.aeval (N * a) P.derivative ≠ 0 := by
  obtain ⟨A, _, _, f, z, r, e⟩ : ∃ (A : Type) (_ : Field A) (_ : NumberField A) (f : A →+* F) (z : A), finrank ℚ A ≤ g ∧ f z = a :=
    ⟨IntermediateField.adjoin ℚ {a}, inferInstance, inferInstance, algebraMap _ F, IntermediateField.AdjoinSimple.gen ℚ a,
      (IntermediateField.adjoin.finrank (Algebra.IsIntegral.isIntegral a)).trans_le d, rfl⟩
  replace e : N * a = f.toIntAlgHom (N * z) := by rw [map_mul, map_natCast, ← e]; rfl
  rw [e] at i h ⊢
  letI := f.toAlgebra
  obtain ⟨P, p1, p2, projection_eq_of_bracket_eq_zero, transpose_mul_form_eq_form_mul⟩ := exists_bounded_integral_polynomial (z := N * z) r exi_122 ((isIntegral_algHom_iff f.toIntAlgHom f.injective).1 i) fun v => by
    obtain ⟨w, rfl⟩ := InfinitePlace.comap_surjective (K := F) v
    exact h w
  exact ⟨P, p1, p2, by rw [Polynomial.aeval_algHom_apply, projection_eq_of_bracket_eq_zero, map_zero], by
    rw [Polynomial.aeval_algHom_apply]; exact (map_ne_zero_iff _ f.injective).2 transpose_mul_form_eq_form_mul⟩
theorem shear_residue_pair : log_sum_bound_for_affine_relations := fun E Λ B _ _ _ _ n g mu y u H Δ N c dl d is_compatible_lie_extension valuation_scale_dominates hm bu H0 hy ne v j wed_100 hj α β => by
  classical
  have n0 : (N : E) ≠ 0 := Nat.cast_ne_zero.2 is_compatible_lie_extension.ne'
  have n1 : (1 : ℝ) ≤ N := Nat.one_le_cast.2 is_compatible_lie_extension
  have infinite_place_nat_cast_5 : ∀ p : InfinitePlace E, p N = N := fun p => by rw [← p.norm_embedding_eq]; simp
  have homogeneous_eval_ne_zero_and_place : ∀ l (p : InfinitePlace E), p (N * mu l) ≤ (N * N : ℕ) := fun l p => by
    rw [map_mul, infinite_place_nat_cast_5, Nat.cast_mul]; exact mul_le_mul_of_nonneg_left ((hm l).2 p) N.cast_nonneg
  choose P p1 p2 projection_eq_of_bracket_eq_zero transpose_mul_form_eq_form_mul using fun l => exists_bounded_integer_polynomial (d l) (mul_pos is_compatible_lie_extension is_compatible_lie_extension) (hm l).1 (homogeneous_eval_ne_zero_and_place l)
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
    have := ValuedPolynomialAlgebra.LocalPolynomialBounds.power_series_map_of_derivations (a := (N : E) • ![1, mu l]) (b := (1 : Unit → E)) (fun z => n0 ((mul_one _).symm.trans (congrFun z 0))) one_ne_zero
      (mul_pos is_compatible_lie_extension is_compatible_lie_extension) (fun p => Fin.forall_fin_two.2 ⟨⟨(), by simp [infinite_place_nat_cast_5, is_compatible_lie_extension, n1]⟩, (), by simpa using homogeneous_eval_ne_zero_and_place l p⟩)
      fun p => Fin.forall_fin_two.2 ⟨⟨(), by simpa using finite_place_nat_le_one p N⟩, (), by simpa using abs_le_one_of_is_integral p (hm l).1⟩
    rw [commutator_map_smul _ n0, lie_hom_of_commutator.eq_1 1, logHeight_one, zero_div] at this
    exact this.trans (add_le_add H0 (eta_100 (Nat.cast_pos.2 (mul_pos is_compatible_lie_extension is_compatible_lie_extension))))
  have h2 : N * N + 𝓔 (T 4 g) * (𝓔 (T 4 g)).factorial * 3 ≤ T 30 g :=
    have a : ∀ {a} j, a ≤ g → Le j (T 18 g) a := fun _ h => .measure_singleton_eq_zero (exists_alg_hom_of_relations 18 h)
    flat_local_transfer_1 5 18 (((a 3 valuation_scale_dominates).mul (a 3 valuation_scale_dominates)).add (((Le.measure_singleton_eq_zero hE).mul (Le.measure_singleton_eq_zero hE).norm_group_error_le).mul .exists_exponential_counting_parameters))
  have D1 := one_le_log_norm_discr_sum dl
  have h3 : ((N * N : ℕ) : ℝ) + (𝓔 (T 4 g) * (𝓔 (T 4 g)).factorial * 3 : ℕ) * Δ ≤ (T 30 g : ℕ) * Δ :=
    (add_le_add (le_mul_of_one_le_right (Nat.cast_nonneg _) D1) le_rfl).trans ((add_mul _ _ _).ge.trans
      (mul_le_mul_of_nonneg_right ((Nat.cast_add _ _).ge.trans (Nat.cast_le.2 h2)) (zero_le_one.trans D1)))
  refine le_trans (add_le_add ?_ (mul_le_mul_of_nonneg_left ((ArithmeticPolynomials_5.B.ArithmeticPlaces.intertwining_operator_comparison _).trans (mul_le_mul_of_nonneg_left
    dl (Nat.cast_nonneg _))) d0.le)) ((mul_add _ (H + (N * N : ℕ)) _).ge.trans
      (mul_le_mul_of_nonneg_left ((add_assoc _ _ _).trans_le (add_le_add le_rfl h3)) d0.le))
  rw [one_div_mul_eq_div, div_le_iff₀' (by positivity), ← Nat.cast_succ, ← nsmul_eq_mul]
  exact h1.trans (nsmul_le_nsmul_left (by positivity) ((exists_alg_hom_of_relations 4 cs).trans (Nat.le_succ _)))
end
end AlgebraicCoordinates.ArithmeticExtensions
