import P.ExistsMonicDivisionDegreeBound_M25418
import P.LeExpandedBoundOfLevelLe_M09462
import P.PolynomialMethodsValuationExtensionPri_M72662
import P.NumberFieldValuationConditionHolds_M39409
import P.ArithmeticValuationConditionHolds_M06449
import P.DefinableCoordinateBounds_M41969
import P.WeightedMonomialMem_M36280

set_option autoImplicit false
set_option linter.all false
noncomputable section
namespace PolynomialMethods.prime_finset_condition_6.matrix_submodule
open Matrix Finset MvPolynomial PolynomialMethods.AckermannBounds_1
open PolynomialMethods.K (coordinate_row_pairing ScaleDominates BoundedProjectionData quotient_mem_of_not_exceptional)
variable {F : ℕ → ℕ} {R R' k : ℕ} {σ τ : Type} {E : IntermediateField ℚ ℂ}
def valuation_tuple_equivalent (R : ℕ) {σ K : Type} [CommRing K] (x : σ → K) : Prop := ∀ i, is_dependent_over_set R (x i)
def WeightedIrreducibilityBounds (R : ℕ) {σ τ K : Type} [CommRing K] (M : Matrix σ τ K) : Prop := ∀ i j, is_dependent_over_set R (M i j)
theorem blm_100 (b : ContainsSpecialLinear_1 R) (h : k ≤ 65536 := by omega) : k ≤ R := h.trans b
theorem semiconj_complexify_pow (h : k ≤ R) : k + 1 ≤ exists_uniform_valuation_bound_of_is_algebraic R := by nlinarith [reduced_gram_coordinate_bound R]
theorem valuation_tuple_equivalent.mono {x : σ → ℂ} (l : R ≤ R') (h : valuation_tuple_equivalent R x) : valuation_tuple_equivalent R' x := fun i => is_dependent_over_set_mono_1 (h i) l
theorem valuation_parameter_iff [Fintype σ] {x : σ → ℂ} : dependent_automorphy_entries ℂ R x ↔ valuation_tuple_equivalent R x := ⟨fun h i => h (i, ()), fun h j => h j.1⟩
theorem valuation_tuple_single {K : Type} [CommRing K] [DecidableEq σ] (b : ContainsSpecialLinear_1 R) (i : σ) : valuation_tuple_equivalent R (Pi.single i 1 : σ → K) := fun j => by
  rw [Pi.single_apply]
  split_ifs
  exacts [Int.cast_one (R := K) ▸ exists_int_eq_coordinate (Int.ofNat_le.2 (blm_100 b (k := 1))) (blm_100 b), zero_is_dependent (blm_100 b)]
theorem lie_102 {β : Type} [WeightedAutomorphyFactor ℂ β] {S : β → Prop} (b : ContainsSpecialLinear_1 R) (c : smooth_transition_chain_rule ℂ β ≤ R) (d : bounded_automorphy_condition R S) (h : {x | S x}.Countable) {x : β} (s : S x) :
    dependent_automorphy_entries ℂ (A 3 R) x :=
  PolynomialMethods.K.ValuedSubfields_1.weighted_vanishing_transfer.1 Unit β (A 2 R) (b.trans (le_expanded_bound_of_level_le 2 R)) (Nat.zero_le _) (c.trans (le_expanded_bound_of_level_le 2 R)) () x (·.elim)
    ((PolynomialMethods.estimate_le_of_index_le.polynomial_methods_valuation_extension_principle Unit β R b (Nat.zero_le _) c (fun _ p => S p.2) (fun _ _ _ _ e => d _ _ _ _ (equiv_snd_1 e)) () () x s).2 h).1
variable [Fintype σ]
theorem dimension_complex_pi (c : Fintype.card σ ≤ R) : smooth_transition_chain_rule ℂ (σ → ℂ) ≤ R := ((Fintype.card_prod σ Unit).trans (mul_one _)).trans_le c
theorem valuation_equivalent_of_countable_locus (b : ContainsSpecialLinear_1 R) (c : Fintype.card σ ≤ R) {𝓔 : Set (MvPolynomial σ ℂ)} {x : σ → ℂ} (p : ∀ P ∈ 𝓔, ZeroFreePolydisc R P)
    (h : {y | ∀ P ∈ 𝓔, eval y P = 0}.Countable) (s : ∀ P ∈ 𝓔, eval x P = 0) : valuation_tuple_equivalent (A 3 R) x :=
  valuation_parameter_iff.1 (lie_102 (S := fun y => ∀ P ∈ 𝓔, eval y P = 0) b (dimension_complex_pi c) (fun _ y _ y' e u P m => by
    have k : ∀ y : σ → ℂ, ev (K := ℂ) y (rename (fun i => (i, ())) P) = eval y P := fun y =>
      eval_rename (fun i => (i, ())) (fun p : σ × Unit => y p.1) P
    have z : ∀ y : σ → ℂ, ev (K := ℂ) y (C 0) = 0 := fun y => eval_C 0
    have := e _ _ (zero_free_polydisc_rename (f := fun i => (i, ())) (fun _ _ => congrArg Prod.fst) (p P m)) (zero_free_polydisc_const (zero_is_dependent (blm_100 b)))
    rw [k, k, z, z] at this
    exact this.1 (u P m)) h s)
set_option synthInstance.maxSize 9999 in
set_option synthInstance.maxHeartbeats 200000 in
theorem isolate_weight_component [DecidableEq σ] (b : ContainsSpecialLinear_1 R) (c : Fintype.card σ ≤ R) {M : Matrix σ σ ℂ} {l : ℂ} {x : σ → ℂ} (m : WeightedIrreducibilityBounds R M) (x0 : x ≠ 0) (e : M *ᵥ x = l • x) :
    is_dependent_over_set (A 43 R) l := by
  have := PolynomialMethods.K.automorphic_norm_condition.coordinate_row_pairing PolynomialMethods.estimate_le_of_index_le.number_field_valuation_condition_holds_6 b
  have : ScaleDominates (coordinate_row_pairing b) (Fintype.card σ) 0 := ⟨c⟩
  have : BoundedProjectionData ℂ (coordinate_row_pairing b) M 0 := ⟨fun y => m y.1 y.2.1⟩
  have d : bounded_automorphy_condition (A 40 R) fun l : ℂ => ∃ x : σ → ℂ, ¬ x = 0 ∧ M *ᵥ x = l • x := quotient_mem_of_not_exceptional (coordinate_row_pairing b) 40
  exact iterate_bound_add 3 40 R ▸ lie_102 (β := ℂ) (S := fun l => ∃ x : σ → ℂ, ¬ x = 0 ∧ M *ᵥ x = l • x) (b.trans (le_expanded_bound_of_level_le 40 R)) ((blm_100 b (k := 1)).trans (le_expanded_bound_of_level_le 40 R)) d ((Module.End.finite_hasEigenvalue M.mulVecLin).countable.mono
    fun l ⟨x, a, e⟩ => Module.End.hasEigenvalue_of_hasEigenvector ⟨Module.End.mem_eigenspace_iff.2 e, a⟩) ⟨x, x0, e⟩ ()
theorem exists_local_modular_solution (g : ContainsSpecialLinear_1 R) (c : Fintype.card σ ≤ R) {M : Matrix τ σ ℂ} {b : τ → ℂ} (m : WeightedIrreducibilityBounds R M) (v : valuation_tuple_equivalent R b) (e : ∀ i, b i ∈ E ∧ ∀ j, M i j ∈ E)
    {x : σ → ℂ} (h : M *ᵥ x = b) : ∃ y, M *ᵥ y = b ∧ valuation_tuple_equivalent (A 4 R) y ∧ (∀ j, y j ∈ E) ∧ ∀ j, x j = 0 → y j = 0 := by
  obtain ⟨y, ⟨mixed_anticommutator_eq_scaled_delta, y2⟩, exi_136⟩ := (InvImage.wf Function.support (wellFounded_lt (α := Set σ))).has_min
    {y : σ → ℂ | M *ᵥ y = b ∧ ∀ j, x j = 0 → y j = 0} ⟨x, h, fun _ => id⟩
  have u : ∀ z, M *ᵥ z = b → (∀ j, y j = 0 → z j = 0) → z = y := fun z p q => funext fun i => by_contra fun n => by
    have w : ∀ j, y j = 0 → (y - (y i / (z i - y i)) • (z - y)) j = 0 := fun j a => by simp [a, q j a]
    refine exi_136 _ ⟨by rw [mulVec_sub, mulVec_smul, mulVec_sub, p, mixed_anticommutator_eq_scaled_delta, sub_self, smul_zero, sub_zero], fun j a => w j (y2 j a)⟩
      ⟨fun j a z => a (w j z), fun s => s (fun a => n ((q i a).trans a.symm) : y i ≠ 0) ?_⟩
    simp [div_mul_cancel₀ _ (sub_ne_zero.2 n)]
  obtain ⟨φ, f⟩ := Module.Projective.exists_dual_eq_one E (one_ne_zero' ℂ)
  have k : ∀ a ∈ E, ∀ z, (φ (a * z) : ℂ) = a * φ z := fun a m z => congrArg Subtype.val (φ.map_smul ⟨a, m⟩ z)
  refine ⟨y, mixed_anticommutator_eq_scaled_delta, valuation_equivalent_of_countable_locus (g.trans (le_expanded_bound_of_level_le 1 R)) (c.trans (le_expanded_bound_of_level_le 1 R)) (𝓔 := Set.range (fun i => ∑ o : Option σ, o.elim (C (-1) * C (b i)) fun j => C (M i j) * X j) ∪
    X '' {j | y j = 0}) ?_ ((Set.countable_singleton y).mono fun z a => u z (funext fun i => ?_) fun j p => ?_) ?_, fun j => ?_, y2⟩
  · rintro _ (⟨i, rfl⟩ | ⟨j, -, rfl⟩)
    · refine closed_projective_embedding_mono (monomial_sum_bound (R := exists_uniform_valuation_bound_of_is_algebraic^[8] R) ?_ fun o _ => ?_) (special_linear_small_rank g (k := 12))
      · rw [card_univ, Fintype.card_option]
        exact (semiconj_complexify_pow c).trans (iterate_le_iterate_of_le (k := 1) (by omega) R)
      · cases o
        · exact zero_free_polydisc_mul_1 c (zero_free_polydisc_const (by simpa using exists_int_eq_coordinate (K := ℂ) (c := -1) (by simpa using blm_100 g (k := 1)) (blm_100 g))) (zero_free_polydisc_const (v i)) (blm_100 g)
        · exact zero_free_polydisc_mul_1 c (zero_free_polydisc_const (m i _)) (zero_free_polydisc_variable (blm_100 g) _) (blm_100 g)
    · exact zero_free_polydisc_variable ((blm_100 g).trans (le_expanded_bound_of_level_le 1 R)) j
  · exact Eq.symm (by simpa [neg_add_eq_zero, mulVec, dotProduct] using a _ (.inl ⟨i, rfl⟩))
  · simpa using a _ (.inr ⟨j, p, rfl⟩)
  · rintro _ (⟨i, rfl⟩ | ⟨j, p, rfl⟩)
    · simp [← mixed_anticommutator_eq_scaled_delta, mulVec, dotProduct]
    · simpa using p
  · rw [← u (fun j => φ (y j)) (funext fun i => ?_) fun j a => by simp [a]]
    · exact (φ _).2
    have := k _ (e i).1 1
    rw [mul_one, f, OneMemClass.coe_one, mul_one] at this
    rw [← this, ← mixed_anticommutator_eq_scaled_delta]
    simp only [mulVec, dotProduct, map_sum, AddSubmonoidClass.coe_finset_sum, k _ ((e i).2 _)]
theorem monotone_scale_operator_estimate (h : ∀ R, A 9 R ≤ F R) {M : Matrix τ σ ℂ} {b : τ → ℂ} (g : ContainsSpecialLinear_1 R) (c : Fintype.card σ ≤ R) (m : WeightedIrreducibilityBounds R M) (v : valuation_tuple_equivalent R b) :
    ((∀ i, b i ∈ E ∧ ∀ j, M i j ∈ E) → (∀ x, M *ᵥ x = 0 → x ∈ Submodule.span ℂ {y | M *ᵥ y = 0 ∧ valuation_tuple_equivalent (F R) y ∧ ∀ j, y j ∈ E}) ∧
      ∀ x, M *ᵥ x = b → ∃ y, M *ᵥ y = b ∧ valuation_tuple_equivalent (F R) y ∧ ∀ j, y j ∈ E) ∧
    ∀ x : σ → ℚ, M *ᵥ (fun j => (x j : ℂ)) = b → ∃ y : σ → ℚ, M *ᵥ (fun j => (y j : ℂ)) = b ∧ valuation_tuple_equivalent (F R) y := by
  classical
  have l : A 4 R ≤ F R := (valuation_bound_mono_3 (by omega) R).trans (h R)
  refine ⟨fun e => ⟨fun x => ?_, fun x a => (exists_local_modular_solution g c m v e a).imp fun y p => ⟨p.1, p.2.1.mono l, p.2.2.1⟩⟩, fun x a => ?_⟩
  · refine (InvImage.wf (fun x : σ → ℂ => Function.support x) (wellFounded_lt (α := Set σ))).induction (C := fun x => M *ᵥ x = 0 → x ∈ _) x
      fun x ih a => ?_
    rcases eq_or_ne x 0 with rfl | n
    · exact zero_mem _
    obtain ⟨i, n⟩ := Function.ne_iff.1 n
    obtain ⟨y, mixed_anticommutator_eq_scaled_delta, y2, h_le_4472, distinguished_value_2⟩ := exists_local_modular_solution (E := E) (M := of fun o : Option τ => o.elim (Pi.single i 1) M) (b := Pi.single none 1) (x := (x i)⁻¹ • x) g c
      (fun o => o.rec (valuation_tuple_single g i) m) (valuation_tuple_single g _) (fun o => ⟨by rw [Pi.single_apply]; split_ifs; exacts [one_mem _, zero_mem _],
        o.rec (fun j => by change (Pi.single i 1 : σ → ℂ) j ∈ E; rw [Pi.single_apply]; split_ifs; exacts [one_mem _, zero_mem _]) fun k => (e k).2⟩)
      (funext fun o => o.rec ((single_one_dotProduct i _).trans (inv_mul_cancel₀ n)) fun k =>
        (congrFun (mulVec_smul M _ x) k).trans (by simp [a]))
    have frame_residual : M *ᵥ y = 0 := funext fun k => (congrFun mixed_anticommutator_eq_scaled_delta (some k)).trans (by simp)
    have yi : y i = 1 := (single_one_dotProduct i y).symm.trans (congrFun mixed_anticommutator_eq_scaled_delta none)
    rw [← sub_add_cancel x (x i • y)]
    exact add_mem (ih _ ⟨fun j p z => p (by simp [z, distinguished_value_2 j (by simp [z])]), fun s => s n (by simp [yi])⟩ (by
      rw [mulVec_sub, mulVec_smul, a, frame_residual, smul_zero, sub_zero])) (Submodule.smul_mem _ _ (Submodule.subset_span ⟨frame_residual, y2.mono l, h_le_4472⟩))
  · have g1 := g.trans (translated_subobject_le R)
    obtain ⟨z, ⟨map_zeta_ratio_inv_action, determinant_product_equations_of_fintype⟩, unit_equation_ratio_height_le⟩ := (PolynomialMethods.K.IntermediateFieldArithmetic_1.number_field_valuation_of_arithmetic PolynomialMethods.K.ValuedSubfields_1.arithmetic_valuation_condition_holds (Option σ) (exists_uniform_valuation_bound_of_is_algebraic R) (Set.range fun i o => o.elim (b i) (M i)) g1 (Fintype.card_option.trans_le (semiconj_complexify_pow c)) (by
        rintro _ ⟨i, rfl⟩; exact valuation_parameter_iff.2 fun o => is_dependent_over_set_mono_1 (o.rec (v i) (m i)) (translated_subobject_le R))).2 (X none) (by simpa using blm_100 g1)
      ⟨fun o => o.elim (-1) x, by rintro _ ⟨i, rfl⟩; simp [dotProduct, ← a, mulVec], by simp⟩
    rw [eval_X] at unit_equation_ratio_height_le
    have g2 := g1.trans (le_expanded_bound_of_level_le 1 _)
    have s : ∀ o (ε : ℤ), |ε| = 1 → is_dependent_over_set (A 1 (exists_uniform_valuation_bound_of_is_algebraic R)) (ε * z o) := fun o ε e => by
      rw [← Rat.coe_int_num_of_den_eq_one (determinant_product_equations_of_fintype o).1, ← Int.cast_mul]
      refine exists_int_eq_coordinate ?_ (blm_100 g2)
      have := (determinant_product_equations_of_fintype o).2
      rw [← Rat.coe_int_num_of_den_eq_one (determinant_product_equations_of_fintype o).1] at this
      rw [abs_mul, e, one_mul]
      exact_mod_cast this
    refine ⟨fun j => (-1 : ℤ) * z (some j) * ((1 : ℤ) * z none)⁻¹, funext fun i => ?_, fun j => is_dependent_over_set_mono_1 (dependent_mul (s _ _ rfl) (dependent_inv (s _ _ rfl)) (blm_100 g2))
      ((special_linear_small_rank g2).trans (le_trans ((ack_mono_right 6).iterate 2 (special_linear_small_rank g (k := 1))) ((valuation_bound_mono_3 (k := 3) (by omega) R).trans (h R))))⟩
    have := map_zeta_ratio_inv_action _ ⟨i, rfl⟩
    simp only [dotProduct, Fintype.sum_option, Option.elim, add_eq_zero_iff_eq_neg] at this
    simp only [mulVec, dotProduct]
    push_cast
    simp only [← mul_assoc, ← sum_mul, one_mul, mul_neg, mul_one, neg_mul, sum_neg_distrib]
    rw [← neg_mul, ← this, mul_inv_cancel_right₀ unit_equation_ratio_height_le]
end PolynomialMethods.prime_finset_condition_6.matrix_submodule
