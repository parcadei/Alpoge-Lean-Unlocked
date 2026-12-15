import P.ArithmeticAction_M01580
import P.FinrankAdjoinLeCardOfGaloisLabels_M65432
import P.IsIntegralOfPrimeLocalTests_M07877

set_option autoImplicit false
set_option maxSynthPendingDepth 3
noncomputable section
namespace AlgebraicCoordinates_1
open MvPolynomial hiding funext
open Matrix
open Module (finrank)
variable {K L : Type} [Field K] [Field L] {N e e' k l m : ℕ} {X Y : Set (finite_coordinate_space K N)}
open E291425 (base_field)

def int_102 (f : DifferentialLieComparison K N e) : Set (finite_coordinate_space K N) := {x | x ≠ 0 ∧ ∃ (m n : ℕ) (c : K), m < n ∧ f.arithmeticAction_1^[n] x = c • f.arithmeticAction_1^[m] x}
section
variable {f : DifferentialLieComparison K N e}
theorem action_mem_intertwining (n : ℕ) : ∀ x ∈ int_102 f, (f.iterated_finite_family_bound n).arithmeticAction_1 x ∈ int_102 f := fun x ⟨a, i, j, c, b, d⟩ =>
  ⟨DifferentialLieComparison.arithmetic_action_ne_zero _ a, i, j, c ^ e ^ n, b, by
    rw [DifferentialLieComparison.arithmetic_action_iterate, ← Function.iterate_add_apply, ← Function.iterate_add_apply, add_comm j, add_comm i,
      Function.iterate_add_apply, Function.iterate_add_apply, d, ← DifferentialLieComparison.arithmetic_action_iterate, DifferentialLieComparison.matrix_action_smul, DifferentialLieComparison.arithmetic_action_iterate]⟩
theorem primitive_element_self_presentation (n : ℕ) : (f.iterated_finite_family_bound n).PrimitiveElementPresentation (int_102 f) (int_102 f) := fun x a =>
  ⟨1, one_ne_zero, by rw [one_smul]; exact action_mem_intertwining n x a⟩
theorem intertwining_of_weighted_pullback : f.PrimitiveElementPresentation (int_102 f) (int_102 f) := fun x a => by simpa [DifferentialLieComparison.arithmetic_action_iterate] using primitive_element_self_presentation 1 x a
theorem smul_mem_of_ne_zero {c : K} (h : c ≠ 0) : ∀ x ∈ int_102 f, c • x ∈ int_102 f := fun x ⟨a, i, j, t, b, d⟩ =>
  ⟨smul_ne_zero h a, i, j, c ^ e ^ j * t / c ^ e ^ i, b, by
    simp only [← DifferentialLieComparison.arithmetic_action_iterate] at d ⊢
    rw [DifferentialLieComparison.matrix_action_smul, DifferentialLieComparison.matrix_action_smul, d, smul_smul, smul_smul, div_mul_cancel₀ _ (pow_ne_zero _ h)]⟩
theorem conjugate_locus_eq_image (u : GL (Fin (N + 1)) K) : int_102 (f.conj u u) = (u.1 *ᵥ ·) '' int_102 f := by
  have i := mulVec_injective_iff_isUnit.2 u.isUnit
  ext y
  obtain ⟨x, rfl⟩ := mulVec_surjective_iff_isUnit.2 u.isUnit y
  have s := fun n => Function.Semiconj.iterate_right (f := u.1.mulVec) (fun x => (f.arithmetic_action_conjugation u u x).symm) n x
  refine Iff.trans ?_ i.mem_set_image.symm
  simp only [int_102, Set.mem_setOf_eq, ← s, ← mulVec_smul, i.eq_iff, i.ne_iff' (mulVec_zero _)]
theorem uniform_polynomial_criterion.polynomial_expression_bound_map_of_monomials {p : finite_coordinate_space K N → Prop} (h : uniform_polynomial_criterion k X p) (u : GL (Fin (N + 1)) K) :
    uniform_polynomial_criterion k ((u.1 *ᵥ ·) '' X) fun y => ∃ x ∈ X, p x ∧ u.1 *ᵥ x = y := by
  obtain ⟨G, m, n, a, b, c⟩ := h
  refine ⟨_, _, (DifferentialLieComparison.polynomial_expression_bound_map_of_monomials u⁻¹).bind_ne_zero_of_ne_zero one_pos n, a.aeval _ (DifferentialLieComparison.polynomial_expression_bound_map_of_monomials u⁻¹).hom, by omega, ?_⟩
  rintro _ ⟨x, y, rfl⟩ z
  rw [DifferentialLieComparison.eval_bind_eq_eval_action, DifferentialLieComparison.linear_action_eq_mul_vec, mulVec_mulVec, u.inv_mul, one_mulVec] at z
  exact ⟨x, y, c x y z, rfl⟩
theorem intertwining_of_inverse_relations (h : f.PrimitiveElementPresentation X X) (e0 : 0 < e) (s s' : K →+* L) {γ : Fin (N + 1) → EmbeddingParameters L N} (a : ∀ i, (γ i).IsHomogeneous m)
    (o : uniform_polynomial_criterion k X fun x => ∃ a : L, a ≠ 0 ∧ ∀ i, eval (s ∘ x) (γ i) = a * s' (x i))
    (g : GeneralPosition_1 (2 * (e * m) + (k + e * k)) X) (i j) : bind₁ (fun l => map s (f.F l)) (γ i) * bind₁ γ (map s' (f.F j)) =
      bind₁ (fun l => map s (f.F l)) (γ j) * bind₁ γ (map s' (f.F i)) := by
  have b := fun i j => ((a i).aeval _ (f.map s).hom).mul (((f.map s').hom j).aeval _ a)
  refine sub_eq_zero.1 (general_position_iff.1 ((map_gen s).2 (g.intertwining_of_right_inverse (o.eve_100 (h.pull e0 o)))) _ _ ((b i j).sub (b j i))
    (by rw [mul_comm m, two_mul]) ?_)
  rintro _ ⟨x, ⟨-, ⟨t, -, u⟩, c, c0, -, t', -, u'⟩, rfl⟩
  have v : ∀ i, s c ^ m * eval (s ∘ x) (bind₁ (fun l => map s (f.F l)) (γ i)) = t' * (s' c * s' (f.arithmeticAction_1 x i)) := fun i => by
    rw [← map_mul, ← smul_eq_mul c, ← Pi.smul_apply, ← u', eval_bind_2, ← eval_smul_of_homogeneous (a i)]
    congr 2
    exact funext fun l => (congrArg (s c * ·) (eval_map_algebra_map_eq_aeval _ _ _)).trans (map_mul s _ _).symm
  have w : ∀ i, eval (s ∘ x) (bind₁ γ (map s' (f.F i))) = t ^ e * s' (f.arithmeticAction_1 x i) := fun i => by
    rw [eval_bind_2, show (fun i => eval (s ∘ x) (γ i)) = t • s' ∘ x from funext u, eval_smul_of_homogeneous ((f.hom i).map s'), eval_map_algebra_map_eq_aeval]
    rfl
  refine (mul_eq_zero.1 ?_).resolve_left (pow_ne_zero m ((map_ne_zero s).2 c0))
  rw [map_sub, map_mul, map_mul, mul_sub, ← mul_assoc, ← mul_assoc, v, v, w, w]
  ring
theorem Frame.exists_intermediate_field_with_indep_generators {ι : Type} {u : GL (Fin (N + 1)) K} (h : Frame ((u.1 *ᵥ ·) '' X)) (s s' : ι → K →+* L)
    (A : ι → GL (Fin (N + 1)) L) (a : ∀ p, ∀ x ∈ X, ∃ c : L, (A p).1 *ᵥ (s p ∘ x) = c • s' p ∘ x) {x} (b : x ∈ X)
    (x0 : x ≠ 0) : ∃ (c : K) (y : finite_coordinate_space K N), c ≠ 0 ∧ u.1 *ᵥ x = c • y ∧ ∀ i p, s p (y i) = s' p (y i) := by
  obtain ⟨i, hi⟩ := Function.ne_iff.1 (DifferentialLieComparison.linear_action_eq_mul_vec u x ▸ (DifferentialLieComparison.polynomial_expression_bound_map_of_monomials u).arithmetic_action_ne_zero x0)
  replace hi : (u.1 *ᵥ x) i ≠ 0 := hi
  refine ⟨_, _, hi, (smul_inv_smul₀ hi _).symm, fun j p => ?_⟩
  have m : ∀ (s : K →+* L) x, s ∘ (u.1 *ᵥ x) = (u.map s).1 *ᵥ (s ∘ x) := fun s x => funext (s.map_mulVec _ x)
  have k : ∀ y ∈ (u.1 *ᵥ ·) '' X, ∃ c : L, (u.map (s' p) * A p * (u.map (s p))⁻¹).1 *ᵥ (s p ∘ y) = c • s' p ∘ y := by
    rintro _ ⟨x, y, rfl⟩
    refine (a p x y).imp fun c w => ?_
    rw [m, m, mulVec_mulVec, ← Units.val_mul, inv_mul_cancel_right, Units.val_mul, ← mulVec_mulVec, w, mulVec_smul]
  obtain ⟨t, ht⟩ := h.scalar_of_frame_preserved _ _ k
  obtain ⟨c, w⟩ := k _ ⟨x, b, rfl⟩
  have t0 : t ≠ 0 := fun z => Units.ne_zero _ (ht.trans (by rw [z, zero_smul]))
  rw [ht, smul_mulVec, one_mulVec] at w
  replace w : ∀ i, t * s p ((u.1 *ᵥ x) i) = c * s' p ((u.1 *ᵥ x) i) := congrFun w
  rw [Pi.smul_apply, smul_eq_mul, ← div_eq_inv_mul, map_div₀, map_div₀, ← mul_div_mul_left _ _ t0, w, w,
    mul_div_mul_left _ _ (left_ne_zero_of_mul (w i ▸ mul_ne_zero t0 ((map_ne_zero _).2 hi)))]
variable [NumberField K]
theorem polynomial_subspace_of_growth (e2 : 2 ≤ e) {C : ℝ} (h : ∀ z, z ≠ 0 → e * ht z ≤ ht (f.arithmeticAction_1 z) + C) : wit_100 C (int_102 f) := by
  rintro x ⟨a, i, j, c, b, d⟩
  refine ⟨a, not_lt.1 fun n => ?_⟩
  have z : ∀ n, f.arithmeticAction_1^[n] x ≠ 0 := fun n => DifferentialLieComparison.arithmetic_action_iterate f n x ▸ DifferentialLieComparison.arithmetic_action_ne_zero _ a
  have s : ∀ n, C < ht (f.arithmeticAction_1^[n] x) → ht (f.arithmeticAction_1^[n] x) < ht (f.arithmeticAction_1^[n + 1] x) := fun n w => by
    rw [Function.iterate_succ_apply']
    linarith [h _ (z n), mul_le_mul_of_nonneg_right (show (2 : ℝ) ≤ e by exact_mod_cast e2)
      (show 0 ≤ ht (f.arithmeticAction_1^[n] x) from integer_invariant_nonneg _)]
  refine (strictMono_nat_of_lt_succ (fun k => s k (k.rec n fun k w => w.trans (s k w))) b).ne' ?_
  exact (congrArg ht d).trans (commutator_map_smul _ fun w => z j (by rw [d, w, zero_smul]))
theorem exists_polynomial_subspace_bound (e2 : 2 ≤ e) : ∃ U : ℕ, wit_100 U (int_102 f) := by
  obtain ⟨C, h⟩ := E291425.exists_homogeneous_height_bound f.F e f.hom f.eq_zero_of_residue_pairings
  obtain ⟨U, hU⟩ := exists_nat_ge (C / finrank ℚ K)
  refine ⟨U, polynomial_subspace_of_growth e2 fun z _ => le_trans ?_ (add_le_add_right hU _)⟩
  rw [ht, ht, ← mul_div_assoc, ← add_div]
  exact div_le_div_of_nonneg_right (neg_le_sub_iff_le_add.1 (abs_le.1 (h z)).1) (number_field_finrank_pos K).le
theorem exi_100 (e2 : 2 ≤ e) {V : ℝ} (o : uniform_polynomial_criterion k (int_102 f) fun x => ht x ≤ V)
    (g : GeneralPosition_1 (2 * (AlgebraicCoordinates_1.X.combine_algebra_blocks N e + e) + (k + e * k)) (int_102 f)) : wit_100 (algebraic_relation_of_cofinite_specializations N (AlgebraicCoordinates_1.X.combine_algebra_blocks N e + e) * (V + 1)) (int_102 f) :=
  polynomial_subspace_of_growth e2 fun _ => height_le_of_homogeneous_decomposition (Y := {x ∈ int_102 f | ht x ≤ V}) (fun i => by
      obtain ⟨A, -, w⟩ := AlgebraicCoordinates_1.X.exists_homogeneous_decomposition_2 f (by omega) (Nat.le_add_right _ _) (isHomogeneous_X_pow i _)
      exact Ideal.mem_span_range_iff_exists_fun.2 ⟨A, w.symm⟩)
    (fun _ a => a.2.2) (g.intertwining_of_right_inverse (o.eve_100 (intertwining_of_weighted_pullback.pull (by omega) o))) (fun _ a => ⟨a.1.1, a.2.1⟩) fun _ a => ⟨a.1.1, a.2⟩
end

theorem number_field_extension_condition_holds_5 : number_field_extension_condition_123 := by
  intro arch ⟨L, k, c, desc⟩ lin exi_138 δ directional_and_weierstrass_derivations
  obtain ⟨isa_101, arch⟩ := arch 2 one_le_two
  obtain ⟨extension_set_of_finset, κ, lin⟩ := lin δ directional_and_weierstrass_derivations
  obtain ⟨C, hC⟩ : ∃ C, C = algebraic_relation_of_cofinite_specializations 2 (AlgebraicCoordinates_1.X.combine_algebra_blocks 2 δ + δ) := ⟨_, rfl⟩
  obtain ⟨t, exi_138⟩ := exi_138 (650 * (C + 1))⁻¹ (by positivity)
  obtain ⟨b, exi_138⟩ := exi_138 (δ ^ t) (Nat.lt_pow_self directional_and_weierstrass_derivations).le
  obtain ⟨w, hw⟩ : ∃ w, w = c + b + b * c + 2 * C + 4 + isa_101 + extension_set_of_finset + κ + 2 * δ ^ t + 2 * (AlgebraicCoordinates_1.X.combine_algebra_blocks 2 δ + δ) := ⟨_, rfl⟩
  obtain ⟨E, hE⟩ : ∃ E, E = k + 4 + (1 + (k + 2) * isa_101) := ⟨_, rfl⟩
  refine ⟨(δ * w) ^ E, w * E, fun K _ _ f₀ => ?_⟩
  classical
  suffices ¬ GeneralPosition_1 ((δ * w) ^ E * finrank ℚ K ^ (w * E)) (int_102 f₀.derivation_compatibility_of_realizations) from
    let ⟨G, m, a, b, c, d⟩ := not_not.1 this
    ⟨G, m, a, b, c, fun x y z => by_contra (d x ⟨y, z⟩)⟩
  intro g
  have ex : ∃ (U : ℕ) (u : GL (Fin 3) K), wit_100 U ((u.1 *ᵥ ·) '' int_102 f₀.derivation_compatibility_of_realizations) :=
    (exists_polynomial_subspace_bound directional_and_weierstrass_derivations).imp fun U h => ⟨1, conjugate_locus_eq_image (f := f₀.derivation_compatibility_of_realizations) 1 ▸ h⟩
  obtain ⟨u₀, lo⟩ := Nat.find_spec ex
  have exi_136 : ∀ (u v : GL (Fin 3) K) (V : ℕ), wit_100 V ((v.1 *ᵥ ·) '' ((u.1 *ᵥ ·) '' ((u₀.1 *ᵥ ·) '' int_102 f₀.derivation_compatibility_of_realizations))) →
      Nat.find ex ≤ V := fun u v V h => Nat.find_min' ex ⟨v * (u * u₀), by
    simpa only [Set.image_image, mulVec_mulVec, Units.val_mul] using h⟩
  replace g := g.polynomial_expression_bound_map_of_monomials u₀
  generalize Nat.find ex = U at lo exi_136
  rw [← conjugate_locus_eq_image] at lo exi_136 g
  generalize f₀.derivation_compatibility_of_realizations.conj u₀ u₀ = f at lo exi_136 g
  have d1 : 1 ≤ finrank ℚ K := Module.finrank_pos
  obtain ⟨a, a1, a2⟩ : ∃ a, w * finrank ℚ K ^ w ≤ δ ^ a ∧ δ ^ a ≤ δ * (w * finrank ℚ K ^ w) :=
    ⟨_, (Nat.lt_pow_succ_log_self directional_and_weierstrass_derivations _).le, (pow_succ' _ _).trans_le
      (Nat.mul_le_mul_left _ (Nat.pow_log_le_self _ (by rw [hw]; positivity)))⟩
  have le : ∀ x y, x ≤ w → y ≤ w → x * finrank ℚ K ^ y ≤ δ ^ a := fun x y p q =>
    (Nat.mul_le_mul p (Nat.pow_le_pow_right d1 q)).trans a1
  have siegel_family_bound : w ≤ δ ^ a := by simpa using le w 0 le_rfl w.zero_le
  have F : ∃ F : DifferentialLieComparison K 2 (δ ^ a), F.PrimitiveElementPresentation (int_102 f) (int_102 f) := ⟨_, primitive_element_self_presentation a⟩
  have F' : ∃ F : DifferentialLieComparison K 2 ((δ ^ a) ^ (k + 2)), F.PrimitiveElementPresentation (int_102 f) (int_102 f) := pow_mul δ a _ ▸ ⟨_, primitive_element_self_presentation _⟩
  generalize δ ^ a = W at *
  obtain ⟨F, hF⟩ := F
  have singleton_height_bound_iff : 1 ≤ W := by omega
  replace g : ∀ n, n ≤ W ^ E → GeneralPosition_1 n (int_102 f) := fun n h => g.mono (h.trans ((Nat.pow_le_pow_left a2 E).trans_eq
    (by rw [← mul_assoc, mul_pow, pow_mul]))) subset_rfl
  have up : ∀ x i, x ≤ W → x * W ^ i ≤ W ^ (i + 1) := fun x i h => (Nat.mul_le_mul_right _ h).trans_eq (pow_succ' _ _).symm
  rcases le_total U (W ^ (k + 1)) with hU | hU
  · obtain ⟨F', hF'⟩ := F'
    have lo' : wit_100 (W ^ (k + 1) : ℕ) (int_102 f) := fun x y => ⟨(lo x y).1, (lo x y).2.trans (Nat.cast_le.2 hU)⟩
    refine arch K _ F' _ _ _ (Nat.one_le_cast.2 (Nat.one_le_pow _ _ singleton_height_bound_iff)) ?_ hF' lo' lo' (g _ ?_)
    · exact_mod_cast up _ _ (by simpa using le isa_101 1 (by omega) (by omega))
    · rw [← pow_mul]
      exact (up _ _ (by omega)).trans (Nat.pow_le_pow_right singleton_height_bound_iff (by omega))
  have p0 : W ≤ W ^ (k + 1) := Nat.le_self_pow k.succ_ne_zero W
  have p1 := up 4 k (by omega)
  have p2 := up 4 (k + 1) (by omega)
  have projection_eq_of_bracket_eq_zero := up 4 (k + 1 + 1) (by omega)
  have transpose_mul_form_eq_form_mul := (up 4 (k + 1 + 1 + 1) (by omega)).trans (Nat.pow_le_pow_right singleton_height_bound_iff (show _ ≤ E by omega))
  obtain ⟨EvenAutomorphicFunctionConditions, t1, t2⟩ := desc K W U _ (fun _ => F) (fun _ => int_102 f) (le c c (by omega) (by omega))
    (by exact_mod_cast (show W ^ k ≤ U by omega)) (fun _ _ => ⟨le_rfl, Nat.le_self_pow two_ne_zero W, hF⟩) fun _ _ => lo
  replace lin := (lin K ⟨f.F, f.hom, f.eq_zero_of_residue_pairings⟩).resolve_left (not_not.2 (g _ ((le extension_set_of_finset κ (by omega) (by omega)).trans
    (by omega))))
  have : ∀ p : {p : (K →+* base_field) × (K →+* base_field) // EvenAutomorphicFunctionConditions p.1 p.2}, ∃ A : GL (Fin 3) base_field,
      uniform_polynomial_criterion (W ^ k) (int_102 f) fun x => ∃ c : base_field, A.1 *ᵥ (p.1.1 ∘ x) = c • p.1.2 ∘ x := fun p => by
    obtain ⟨γ, r, o⟩ := t2 _ _ p.2
    obtain ⟨A, h, e⟩ := lin _ _ _ γ r (by
      obtain ⟨m, -, -, -, m1, dot_product_singleton_words, -⟩ := r
      have := up δ k (by omega)
      have := Nat.mul_le_mul_left δ m1
      exact intertwining_of_inverse_relations intertwining_of_weighted_pullback (by omega) _ _ dot_product_singleton_words o (g _ (by omega)))
    refine ⟨A, o.mono le_rfl subset_rfl fun x y ⟨r, tendsto_inv_pow_at_top_zero, z⟩ => ?_⟩
    replace z : ∀ i, eval (p.1.1 ∘ x) h * (A.1 *ᵥ (p.1.1 ∘ x)) i = r * p.1.2 (x i) := fun i => by
      rw [← z, e, map_mul, ← DifferentialLieComparison.linear_action_eq_mul_vec]; rfl
    obtain ⟨i, hi⟩ := Function.ne_iff.1 y.1
    exact ⟨_ * r, funext fun j => ((eq_inv_mul_iff_mul_eq₀ (left_ne_zero_of_mul (z i ▸ mul_ne_zero tendsto_inv_pow_at_top_zero
      ((map_ne_zero _).2 hi)))).2 (z j)).trans (mul_assoc _ _ _).symm⟩
  choose A hA using this
  have def_101 := (uniform_polynomial_criterion.all Finset.univ fun p _ => hA p).mono (up _ k ((Fintype.card_subtype_le _).trans (by
    simpa [sq, NumberField.Embeddings.card] using le 1 2 (by omega) (by omega)))) subset_rfl fun x _ h p => h p (Finset.mem_univ p)
  obtain ⟨u, fr⟩ := exists_profile_system ((g _ (by omega)).intertwining_of_right_inverse def_101)
  let K₁ : IntermediateField ℚ K := (⨅ p : {p : (K →+* base_field) × (K →+* base_field) // EvenAutomorphicFunctionConditions p.1 p.2},
    p.1.1.eqLocusField p.1.2).toIntermediateField fun q => Subfield.mem_iInf.2 fun p => by
      simp [RingHom.mem_eqLocusField]
  replace t1 := t1 K₁ fun σ σ' h x y => Subfield.mem_iInf.1 y ⟨(σ, σ'), h⟩
  have ist_100 : uniform_polynomial_criterion (W ^ (k + 1)) (int_102 (f.conj u u)) fun x => ∃ (c : K) (y : finite_coordinate_space K₁ 2), c ≠ 0 ∧ x = c • algebraMap K₁ K ∘ y :=
    (def_101.polynomial_expression_bound_map_of_monomials u).mono le_rfl (conjugate_locus_eq_image u).le (by
      rintro _ - ⟨x, y, z, rfl⟩
      obtain ⟨c, v, c0, e, h⟩ := fr.exists_intermediate_field_with_indep_generators _ _ A (fun p x h => h.2 p) ⟨y, z⟩ y.1
      exact ⟨c, fun i => ⟨v i, Subfield.mem_iInf.2 (h i)⟩, c0, e⟩)
  have dedekind_valuation_condition_1 : (2 * C + 4 : ℝ) ≤ U := by exact_mod_cast (show 2 * C + 4 ≤ U by omega)
  have C0 := C.cast_nonneg (α := ℝ)
  have lo' : wit_100 (325 * U) (int_102 (f.conj u u)) := fun x y => ⟨y.1, by
    obtain ⟨x, z, rfl⟩ := (conjugate_locus_eq_image u).le y
    have := height_mul_vec_le fr (fun x y => lo x y.1) x
    norm_num at this
    linarith [(lo x z).2]⟩
  replace g := fun n h => (g n h).polynomial_expression_bound_map_of_monomials u
  replace exi_136 := exi_136 u
  rw [← conjugate_locus_eq_image] at g exi_136
  generalize f.conj u u = f' at *
  generalize algebraMap K₁ K = ι at ist_100
  have exists_continuous_polynomial_divided_difference : finrank ℚ K₁ ≤ finrank ℚ K := LinearMap.finrank_le_finrank_of_injective (f := K₁.val.toLinearMap)
    K₁.val.injective
  have s1 := up (δ ^ t) (k + 1) (by omega)
  obtain ⟨Φ, r, tendsto_inv_pow_at_top_zero, hΦ⟩ := (f'.iterated_finite_family_bound t).ten_variable_degree_induction ι (X := {y | ∃ (c : K) (z : finite_coordinate_space K₁ 2), (f'.iterated_finite_family_bound t).arithmeticAction_1 (ι ∘ y) = c • ι ∘ z})
    ((map_gen ι).1 (((g _ (by omega)).intertwining_of_right_inverse (ist_100.eve_100 ((primitive_element_self_presentation t).pull (by positivity) ist_100))).smul (by
      rintro _ ⟨-, ⟨c, y, c0, rfl⟩, c', c1, -, c'', z, -, e⟩
      rw [DifferentialLieComparison.matrix_action_smul, smul_smul, ← eq_inv_smul_iff₀ (mul_ne_zero c1 (pow_ne_zero _ c0)), smul_smul] at e
      exact ⟨c⁻¹, inv_ne_zero c0, y, ⟨_, z, e⟩, (inv_smul_smul₀ c0 _).symm⟩))) fun _ h => h
  have lo₁ : wit_100 (325 * U) {y | ι ∘ y ∈ int_102 f'} := fun y h =>
    ⟨fun z => h.1 (by rw [z]; exact funext fun _ => map_zero ι), (map_ad_intertwiner ι y).symm.trans_le (lo' _ h).2⟩
  obtain ⟨v, G, m, n, g1, g2, lift_compatibility_of_intertwining⟩ := exi_138 K₁ Φ _ _ _ (by
      have eventually_zero_of_wronskian_eq_zero : (0 : ℝ) < W := by exact_mod_cast singleton_height_bound_iff
      have bracket_quadratic_form_le : (b * finrank ℚ K₁ ^ b : ℝ) ≤ b * finrank ℚ K ^ b := by gcongr
      have definable_formula_exists_arrays : (b * finrank ℚ K ^ b : ℝ) ≤ U := by exact_mod_cast (le b b (by omega) (by omega)).trans (p0.trans hU)
      have eva_104 : (b * finrank ℚ K ^ b * (c * finrank ℚ K ^ c) : ℝ) ≤ W := by
        rw [mul_mul_mul_comm, ← pow_add]; exact_mod_cast le (b * c) (b + c) (by omega) (by omega)
      have definable_exists_finite_coefficient_data : (W * W ^ k : ℝ) ≤ U := by rw [← pow_succ']; exact_mod_cast hU
      refine (mul_le_mul_of_nonneg_left (add_le_add_right t1 1) (by positivity)).trans
        ((mul_le_mul_of_nonneg_right bracket_quadratic_form_le (by positivity)).trans ?_)
      rw [mul_add, ← mul_assoc]
      linarith [mul_le_mul_of_nonneg_right eva_104 (show (0 : ℝ) ≤ U / W + W ^ k by positivity), mul_div_cancel₀ (U : ℝ) eventually_zero_of_wronskian_eq_zero.ne'])
    (fun y h => ⟨1, one_ne_zero, by
      change ι ∘ _ ∈ int_102 f'
      convert smul_mem_of_ne_zero tendsto_inv_pow_at_top_zero _ (action_mem_intertwining t _ h) using 1
      rw [one_smul]
      exact funext fun i => (eval_map_algebra_map_eq_aeval _ _ _).symm.trans (by rw [hΦ, map_mul, eval_C]; rfl)⟩) lo₁ lo₁
  have matrix_criterion_of_valuation_reduction : uniform_polynomial_criterion (W ^ (k + 1 + 1)) (int_102 (f'.conj (v.map ι) (v.map ι))) fun x => ht x ≤ (650 * (C + 1 : ℝ))⁻¹ * (325 * U) :=
    ((ist_100.eve_100 (q := fun x => eval x (map ι G) ≠ 0) ⟨_, m, (map_ne_zero_iff _ (map_injective ι ι.injective)).2 n,
      g1.map ι, g2, fun _ _ => id⟩).polynomial_expression_bound_map_of_monomials (v.map ι)).mono (by omega) (conjugate_locus_eq_image _).le (by
      rintro _ - ⟨_, h, ⟨⟨c, y, c0, rfl⟩, z⟩, rfl⟩
      rw [eval_smul_of_homogeneous (g1.map ι), eval_map_algebra_map_eq_aeval] at z
      rw [mulVec_smul, height_eq_of_complex_coordinates_eq, commutator_map_smul _ c0, ← show ι ∘ (v.1 *ᵥ y) = (v.map ι).1 *ᵥ (ι ∘ y) from
        funext (ι.map_mulVec _ y), map_ad_intertwiner]
      exact lift_compatibility_of_intertwining y (inv_smul_smul₀ c0 (ι ∘ y) ▸ smul_mem_of_ne_zero (inv_ne_zero c0) _ h :) ((map_ne_zero ι).1 (right_ne_zero_of_mul z)))
  have s2 := up δ (k + 1 + 1) (by omega)
  have := exi_100 directional_and_weierstrass_derivations matrix_criterion_of_valuation_reduction (conjugate_locus_eq_image (f := f') (v.map ι) ▸ (g _ (by omega)).polynomial_expression_bound_map_of_monomials _)
  rw [conjugate_locus_eq_image, ← hC] at this
  have := exi_136 _ (U - 1) fun x y => ⟨(this x y).1, (this x y).2.trans (by
    have : C * ((650 * (C + 1 : ℝ))⁻¹ * (325 * U)) ≤ U / 2 := by
      rw [mul_left_comm, inv_mul_le_iff₀ (by positivity)]
      linarith
    rw [Nat.cast_pred (by omega)]
    linarith)⟩
  omega

theorem number_field_intermediate_field_condition_5 : number_field_adjoin_condition_1 := by
  intro option_equiv_left_rename_some ch sl δ directional_and_weierstrass_derivations
  obtain ⟨c₁, κ, option_equiv_left_rename_some⟩ := option_equiv_left_rename_some δ directional_and_weierstrass_derivations
  obtain ⟨q, c₂, ch⟩ := ch δ directional_and_weierstrass_derivations
  obtain ⟨lam, c₃, l1, sl⟩ := sl q
  refine ⟨c₂ * (c₁ + c₃ + 1) ^ c₂, (κ + c₃) * c₂, fun K _ _ f S h => not_lt.1 fun n => ?_⟩
  have d1 : 1 ≤ finrank ℚ K := Module.finrank_pos
  obtain ⟨G, m, a, b, c, d⟩ := option_equiv_left_rename_some K f
  obtain ⟨H₀, hH⟩ := ch K f _ (c₃ * finrank ℚ K ^ c₃) S (not_not.2 ⟨G, m, a, b, c, fun x y z => z (d x y.1 y.2)⟩) h
    (lt_of_le_of_lt (by
      rw [mul_assoc, pow_mul, ← mul_pow, add_mul, add_mul, one_mul]
      gcongr
      exacts [Nat.le_add_right _ _, Nat.le_add_left _ _, Nat.one_le_pow _ _ d1]) n)
  obtain ⟨T, hT⟩ := pow_unbounded_of_one_lt (c₃ * (finrank ℚ K : ℝ) ^ c₃ * max H₀ 1) l1
  obtain ⟨C, hC⟩ := hH T
  obtain ⟨H, -, h1, h2, -⟩ := sl K T C _ (le_max_right H₀ 1) fun ν a x y =>
    ⟨(hC ν a x y).1, (hC ν a x y).2.trans (le_max_left _ _)⟩
  exact (h2.trans_lt hT).not_ge (le_mul_of_one_le_left (by positivity) h1)

end AlgebraicCoordinates_1
