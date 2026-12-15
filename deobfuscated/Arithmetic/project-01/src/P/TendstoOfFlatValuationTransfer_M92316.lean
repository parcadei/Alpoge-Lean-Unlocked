import P.WeightNeTopOfCoordinateBounds_M13874
import P.ExistsIterateStablePrimeSubset_M06736
set_option autoImplicit false
set_option maxSynthPendingDepth 3

namespace ValuedFieldExtensions_3.finite_place_chordal_distance_properties
open MvPolynomial IntermediateField Filter ValuedFieldExtensions_6 E291425 ENNReal RationalUltrascale
noncomputable section

section
variable {Ω L Q ι : Type} [Field Ω] [Field L] [Field Q] [Algebra Ω L] [Algebra Ω Q] {M : ℕ}
theorem map_ne_zero_and_degree_eq {P : OrthogonalTripotentDecomposition M Ω} {m : ℕ} (hP : P.IsHomogeneous m) {u} (hu : u ∈ P.support) : ∑ i ∈ u.support, u i = m := by
  simpa [Finsupp.weight_apply, Finsupp.sum] using hP (mem_support_iff.mp hu)
theorem valuation_aeval_le (O : ValuationSubring L) (x : Fin (M + 1) → L) {m : ℕ} {P : OrthogonalTripotentDecomposition M Ω} (hP : P.IsHomogeneous m)
    (hO : ∀ α, algebraMap Ω L (P.coeff α) ∈ O) : O.valuation (aeval x P) ≤ sup_coordinate_valuation O x ^ m := by
  rw [aeval_def, eval₂_eq]
  refine Valuation.map_sum_le _ fun u hu => ?_
  rw [map_mul, map_prod, ← map_ne_zero_and_degree_eq hP hu, ← Finset.prod_pow_eq_pow_sum]
  refine (mul_le_mul' ((O.valuation_le_one_iff _).2 (hO _)) (Finset.prod_le_prod fun i _ => ?_)).trans_eq (one_mul _)
  rw [map_pow]
  exact pow_le_pow_left' (valuation_le_sup_coordinate O x i) _
theorem eval_homogeneous_smul {F : Fin (M + 1) → OrthogonalTripotentDecomposition M Ω} {m : ℕ} (h : ∀ j, (F j).IsHomogeneous m) (c : L) (x : Fin (M + 1) → L) :
    cont_diff_at_complex_linear_apply F (c • x) = c ^ m • cont_diff_at_complex_linear_apply F x := _root_.funext fun j => by
  simp only [cont_diff_at_complex_linear_apply, Pi.smul_apply, smul_eq_mul, aeval_def, eval₂_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun u hu => ?_
  simp only [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, map_ne_zero_and_degree_eq (h j) hu]
  ring
theorem aeval_homogenization (e : L →ₐ[Ω] Q) (z : ι → L) (P : MvPolynomial ι Ω) : e (aeval z P) = aeval (e ∘ z) P :=
  AlgHom.congr_fun (comp_aeval z e) P
theorem embedding_iterate_eval (e : L →ₐ[Ω] Q) (F : Fin (M + 1) → OrthogonalTripotentDecomposition M Ω) (n : ℕ) (z : Fin (M + 1) → L) :
    e ∘ (cont_diff_at_complex_linear_apply F)^[n] z = (cont_diff_at_complex_linear_apply F)^[n] (e ∘ z) :=
  Function.Semiconj.iterate_right (f := fun z : Fin (M + 1) → L => e ∘ z) (ga := cont_diff_at_complex_linear_apply F) (gb := cont_diff_at_complex_linear_apply F)
    (fun z => _root_.funext fun j => aeval_homogenization e z (F j)) n z
theorem aeval_mem_of_integral_coeffs (E : IntermediateField Ω L) {z : ι → L} (h : ∀ j, z j ∈ E) (P : MvPolynomial ι Ω) : aeval z P ∈ E := by
  induction P using MvPolynomial.induction_on with
  | C a => rw [aeval_C]; exact E.algebraMap_mem a
  | add P Q h1 h2 => rw [map_add]; exact add_mem h1 h2
  | mul_X P i h1 => rw [map_mul, aeval_X]; exact mul_mem h1 (h i)
theorem iterate_coordinates_mem_subfield (E : IntermediateField Ω L) (F : Fin (M + 1) → OrthogonalTripotentDecomposition M Ω) (n : ℕ) {z : Fin (M + 1) → L} (h : ∀ j, z j ∈ E) (j) :
    (cont_diff_at_complex_linear_apply F)^[n] z j ∈ E := by
  cases n with
  | zero => exact h j
  | succ n =>
    induction n generalizing j with
    | zero => exact aeval_mem_of_integral_coeffs E h _
    | succ n ih => rw [Function.iterate_succ_apply']; exact aeval_mem_of_integral_coeffs E ih _
theorem exists_finset_valuation_bound_of_mem_adjoin {s : Set L} (S : Subfield L) (h1 : ∀ c, algebraMap Ω L c ∈ S) (h2 : ∀ a ∈ s, a ∈ S) {a : L}
    (ha : a ∈ adjoin Ω s) : a ∈ S := (adjoin_le_iff (T := S.toIntermediateField h1)).2 h2 ha
theorem automorphic_translation_sign (j : L →ₐ[Ω] Q) (s : Set L) : trdeg_of_independent_coordinate_polynomials Ω (j '' s) = trdeg_of_independent_coordinate_polynomials Ω s := by
  rw [trdeg_of_independent_coordinate_polynomials, trdeg_of_independent_coordinate_polynomials, ← adjoin_map]
  exact ((adjoin Ω s).equivMap j).trdeg_eq.symm
theorem algebraic_independence_of_dense_image (e : L →ₐ[Ω] Q) {I : Ideal (OrthogonalTripotentDecomposition M Ω)} {κ : ℕ} {z : ι → Fin (M + 1) → L} (h : compatible_level_coordinates I κ fun i => e ∘ z i) :
    compatible_level_coordinates I κ z := by
  refine ⟨fun i => ⟨fun P hP => e.injective ((aeval_homogenization e _ P).trans (((h.1 i).1 hP).trans (map_zero e).symm)),
    (h.1 i).2.imp fun j hj => e.injective (hj.trans (map_one e).symm)⟩, fun s => ?_⟩
  rw [← h.2 s, ← automorphic_translation_sign e]
  refine congrArg _ (Set.ext fun a => ⟨?_, ?_⟩)
  · rintro ⟨_, ⟨i, hi, j, rfl⟩, rfl⟩; exact ⟨i, hi, j, rfl⟩
  · rintro ⟨i, hi, j, rfl⟩; exact ⟨_, ⟨i, hi, j, rfl⟩, rfl⟩
theorem siegel_coordinate_integrality {k : Type} [Field k] [Algebra k Ω] (Φ : Inv_100 k Ω) (O : ValuationSubring L)
    (h1 : ∀ c : k, algebraMap Ω L (algebraMap k Ω c) ∈ O) (h2 : ∀ i, algebraMap Ω L (Φ.b i) ∈ O) (n : ℕ)
    (x : Fin (Φ.M + 1) → L) (hx : Φ.I ≤ eval_eq_zero_of_mapped_theta_vanishing Ω x) : sup_coordinate_valuation O ((cont_diff_at_complex_linear_apply Φ.F)^[n] x) = sup_coordinate_valuation O x ^ Φ.δ ^ n := by
  induction n generalizing x with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply, ih (cont_diff_at_complex_linear_apply Φ.F x) fun P hP => (aeval_bind₁ x Φ.F P).symm.trans (hx (Φ.maps P hP)),
      Φ.cont_diff_and_polynomial_of_linear_generators L O x h1 h2 hx, ← pow_mul, pow_succ']
theorem homogeneous_family_degree_criterion [CharZero Ω] [Finite ι] {δ t : ℕ} (δ0 : δ ≠ 0) (J : Ideal (OrthogonalTripotentDecomposition M Ω)) (F : Fin (M + 1) → OrthogonalTripotentDecomposition M Ω)
    (G : Fin (M + 1) → Fin (M + 1) → OrthogonalTripotentDecomposition M Ω) (hF : ∀ j, (F j).IsHomogeneous δ) (hG : ∀ i j, (G i j).IsHomogeneous t)
    (hc : ∀ i, X i ^ (t + δ) - ∑ j, G i j * F j ∈ J) (y : ι → Ω) (hy : ∀ a, a ∈ Subfield.closure (Set.range y)) :
    ∃ (s : ℕ) (b : Fin s → Ω), adjoin ℚ (Set.range b) = ⊤ ∧ ∀ (L : Type) [Field L] [Algebra Ω L] (O : ValuationSubring L)
      (x : Fin (M + 1) → L), (∀ i, algebraMap Ω L (b i) ∈ O) → J ≤ eval_eq_zero_of_mapped_theta_vanishing Ω x → sup_coordinate_valuation O (cont_diff_at_complex_linear_apply F x) = sup_coordinate_valuation O x ^ δ := by
  have fin : ∀ P : OrthogonalTripotentDecomposition M Ω, (Set.range fun α => P.coeff α).Finite := fun P =>
    ((P.support.finite_toSet.image fun α => P.coeff α).insert 0).subset (by
      rintro _ ⟨α, rfl⟩
      by_cases h : P.coeff α = 0
      exacts [.inl h, .inr ⟨α, mem_support_iff.2 h, rfl⟩])
  obtain ⟨s, b, hb⟩ := ((Set.finite_range y).union ((Set.finite_iUnion fun j => fin (F j)).union
    (Set.finite_iUnion fun i => Set.finite_iUnion fun j => fin (G i j)))).fin_embedding
  refine ⟨s, b, eq_top_iff.2 fun a _ => (Subfield.closure_le (t := (adjoin ℚ (Set.range b)).toSubfield)).2
    (fun c h => subset_adjoin _ _ (hb.ge (.inl h))) (hy a), fun L _ _ O x hO hx => ?_⟩
  have k : ∀ a ∈ Set.range b, algebraMap Ω L a ∈ O := Set.forall_mem_range.2 hO
  refine le_antisymm (Finset.sup_le fun j _ => valuation_aeval_le O x (hF j) fun α =>
    k _ (hb.ge (.inr (.inl (Set.mem_iUnion.2 ⟨j, α, rfl⟩))))) ?_
  rcases eq_or_ne (sup_coordinate_valuation O x) 0 with h0 | h0
  · rw [h0, zero_pow δ0]; exact zero_le
  refine le_of_mul_le_mul_left ?_ (pow_pos (zero_lt_iff.2 h0) t)
  rw [← pow_add]
  refine map_sup_coordinate_valuation_le O x (· ^ (t + δ)) (zero_pow (by omega)) fun i => ?_
  have e : aeval x (X i ^ (t + δ) - ∑ j, G i j * F j) = 0 := hx (hc i)
  rw [map_sub, map_pow, aeval_X, sub_eq_zero, map_sum] at e
  rw [← map_pow, e]
  refine Valuation.map_sum_le _ fun j _ => ?_
  rw [map_mul, map_mul]
  exact mul_le_mul' (valuation_aeval_le O x (hG i j) fun α =>
    k _ (hb.ge (.inr (.inr (Set.mem_iUnion₂.2 ⟨i, j, α, rfl⟩))))) (valuation_le_sup_coordinate O (cont_diff_at_complex_linear_apply F x) j)

variable [Fintype ι]
theorem sup_coordinate_valuation_equiv {κ : Type} [Fintype κ] (O : ValuationSubring L) (a : ι → L) (e : κ ≃ ι) : sup_coordinate_valuation O (a ∘ e) = sup_coordinate_valuation O a :=
  le_antisymm (Finset.sup_le fun i _ => valuation_le_sup_coordinate O a (e i)) (Finset.sup_le fun i _ => by
    simpa using valuation_le_sup_coordinate O (a ∘ e) (e.symm i))
theorem sup_valuation_option (O : ValuationSubring L) (a : ι → L) : sup_coordinate_valuation O (fun o : Option ι => o.elim 1 a) = max 1 (sup_coordinate_valuation O a) := by
  refine le_antisymm (Finset.sup_le ?_) (max_le ((map_one O.valuation).ge.trans (valuation_le_sup_coordinate O (fun o : Option ι => o.elim 1 a) none))
    (Finset.sup_le fun i _ => valuation_le_sup_coordinate O (fun o : Option ι => o.elim 1 a) (some i)))
  rintro (_ | i) -
  exacts [(map_one O.valuation).trans_le (le_max_left _ _), (valuation_le_sup_coordinate O a i).trans (le_max_right _ _)]
theorem map_sup_coordinate_valuation {e : L →+* Q} {O : ValuationSubring Q} {O' : ValuationSubring L} {φ : O'.ValueGroup →*₀ O.ValueGroup}
    (h1 : Monotone φ) (h2 : ∀ a, φ (O'.valuation a) = O.valuation (e a)) (a : ι → L) : φ (sup_coordinate_valuation O' a) = sup_coordinate_valuation O (e ∘ a) := by
  refine le_antisymm ?_ (Finset.sup_le fun i _ => (h2 _).ge.trans (h1 (valuation_le_sup_coordinate O' a i)))
  obtain ⟨_ | i, h⟩ := sup_coordinate_valuation_attained O' a
  · simp [h]
  · exact (congrArg φ h).trans_le ((h2 _).trans_le (valuation_le_sup_coordinate O (e ∘ a) i))
def descends_to_subfield (E : IntermediateField Ω L) (f : ∀ O : ValuationSubring L, O.ValueGroup) : Prop :=
  ∃ (l : ℕ) (s : Fin l → L), s ≠ 0 ∧ (∀ i, s i ∈ E) ∧ ∀ O, sup_coordinate_valuation O s = f O
variable {E : IntermediateField Ω L}
theorem descends_to_subfield.reindex_bounded_family {a : ι → L} (h0 : a ≠ 0) (h : ∀ i, a i ∈ E) : descends_to_subfield E (sup_coordinate_valuation · a) :=
  ⟨_, a ∘ (Fintype.equivFin ι).symm, fun e => h0 (_root_.funext fun i => by simpa using congrFun e (Fintype.equivFin ι i)),
    fun _ => h _, fun O => sup_coordinate_valuation_equiv O a _⟩
theorem descends_to_subfield.mul {f f'} (h : descends_to_subfield E f) (h' : descends_to_subfield E f') : descends_to_subfield E fun O => f O * f' O := by
  obtain ⟨_, a, a1, a2, a3⟩ := h
  obtain ⟨_, b, evr_100, blm_100, def_100⟩ := h'
  simpa only [ValuedPolynomial_5.ContainsSpecialLinear_1.sup_coordinate_valuation_prod, a3, def_100] using descends_to_subfield.reindex_bounded_family (ValuedPolynomial_5.ContainsSpecialLinear_1.outer_product_ne_zero a1 evr_100) fun p => mul_mem (a2 p.1) (blm_100 p.2)
theorem descends_to_subfield.tendsto_of_flat_valuation_transfer : descends_to_subfield E fun _ => 1 := ⟨1, 1, one_ne_zero, fun _ => one_mem _, fun O => by simp [sup_coordinate_valuation]⟩
theorem descends_to_subfield.pow {f} (h : descends_to_subfield E f) (n : ℕ) : descends_to_subfield E fun O => f O ^ n := by
  induction n with
  | zero => simpa only [pow_zero] using descends_to_subfield.tendsto_of_flat_valuation_transfer
  | succ n ih => simpa only [pow_succ] using ih.mul h
omit [Fintype ι] in
theorem descends_to_subfield.witt_filtration_finset_prod {f : ι → ∀ O : ValuationSubring L, O.ValueGroup} (h : ∀ i, descends_to_subfield E (f i)) (s : Finset ι) :
    descends_to_subfield E fun O => ∏ i ∈ s, f i O := by
  induction s using Finset.cons_induction with
  | empty => exact descends_to_subfield.tendsto_of_flat_valuation_transfer
  | cons i s hi ih => simpa only [Finset.prod_cons] using (h i).mul ih
theorem descends_to_subfield.opt {a : ι → L} (h : ∀ i, a i ∈ E) : descends_to_subfield E fun O => max 1 (sup_coordinate_valuation O a) := by
  simpa only [sup_valuation_option] using descends_to_subfield.reindex_bounded_family (E := E) (a := fun o : Option ι => o.elim 1 a) (fun e => one_ne_zero (congrFun e none))
    (by rintro (_ | i); exacts [one_mem _, h i])
end

variable {σ : RationalUltrascale} {ι : Type} [Fintype ι]
theorem recursive_weight_adjoin_one (a : ι → σ.Q) : ValuedPolynomial_5.ContainsSpecialLinear_1.has_bounded_valuation_representation σ (fun O => max 1 (sup_coordinate_valuation O a)) (σ.recursive_weight_bound fun o : Option ι => o.elim 1 a) :=
  ⟨_, inferInstance, _, fun e => one_ne_zero (congrFun e none), fun O => sup_valuation_option O a, le_rfl⟩
theorem map_rat_mem_of_inv_nat_mem {O : ValuationSubring σ.Q} (h : Over base_field O) (q : ℚ) : (q : σ.Q) ∈ O := by simpa using h q
theorem recursive_weight_pair_le {x : ι → σ.Q} {i} (h : x i = 1) (j) : σ.recursive_weight_bound ![1, x j] ≤ σ.recursive_weight_bound x := by
  simpa using σ.weight_le_of_valuation_le ![1, x j] x (fun e => one_ne_zero (congrFun e 0)) 1 1 one_ne_zero fun O _ => by
    rw [map_one, one_mul, pow_one, pow_one]
    exact Finset.sup_le (Fin.forall_fin_two.2 ⟨fun _ => (congrArg O.valuation h).ge.trans (valuation_le_sup_coordinate O x i),
      fun _ => valuation_le_sup_coordinate O x j⟩)
theorem recursive_weight_eq_zero_of_rational {x : ι → σ.Q} (h : ∀ i, ∃ q : ℚ, x i = q) : σ.recursive_weight_bound x = 0 := by
  rcases eq_or_ne x 0 with rfl | x0
  · exact σ.recursive_weight_const_eq_zero 0
  simpa using σ.weight_le_of_valuation_le x x x0 1 0 one_ne_zero fun O hO => by
    rw [map_one, one_mul, pow_one, pow_zero]
    exact Finset.sup_le fun i _ => (h i).elim fun q e => (O.valuation_le_one_iff _).2 (e ▸ map_rat_mem_of_inv_nat_mem hO q)
theorem derivation_frame_base_change {Ω : Type} [Field Ω] [CharZero Ω] [Algebra Ω σ.Q] (a : Ω) (hr : ArithmeticProjectorData (algebraMap Ω σ.Q a)) (h : IsAlgebraic ℚ a) :
    a ∈ (⊥ : IntermediateField ℚ Ω) := by
  have h1 : IsAlgebraic base_field (algebraMap Ω σ.Q a) :=
    h.ringHom_of_comp_eq (Rat.castHom base_field) (algebraMap Ω σ.Q) (RingHom.injective _) (RingHom.ext_rat _ _)
  obtain ⟨c, hc⟩ := minpoly.mem_range_of_degree_eq_one _ _
    (IsAlgClosed.degree_eq_one_of_irreducible _ (minpoly.irreducible h1.isIntegral))
  obtain ⟨i, h2, q, h3⟩ := ((σ.submodule_limit_of_constant c).and hr).exists
  refine IntermediateField.mem_bot.2 ⟨q, (algebraMap Ω σ.Q).injective ?_⟩
  rw [← hc, h2] at h3
  rw [← hc, h3]
  simp

end
end ValuedFieldExtensions_3.finite_place_chordal_distance_properties
