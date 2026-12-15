import P.AddLePowAddSucc_M30141
import P.NumberFieldIdealConditionHolds_M55077
section

noncomputable section
namespace ExplicitBounds_1.EffectiveSubspace_1
open w_arith w_arith.Roth_1.Subspace_1
open _root_.NumberField Matrix

namespace InfinitePlacePowers

variable {K : Type} [Field K] [NumberField K]

omit [NumberField K] in
theorem infinite_place_int_cast_1 (w : InfinitePlace K) (k : ℤ) : w (k : K) = |(k : ℝ)| := by
  rw [← InfinitePlace.norm_embedding_eq, map_intCast, Complex.norm_intCast]

theorem finite_place_nonneg (v : FinitePlace K) (a : K) : 0 ≤ v a := by
  rw [← FinitePlace.norm_embedding_eq]
  exact norm_nonneg _

theorem finite_place_int_cast_le_one_2 (v : FinitePlace K) (k : ℤ) : v (k : K) ≤ 1 := by
  have h := FinitePlace.norm_le_one K v.maximalIdeal (k : 𝓞 K)
  rw [← FinitePlace.mk_maximalIdeal v, FinitePlace.mk_apply]
  simpa using h

omit [NumberField K] in
theorem infinite_norm_int_cast {n : ℕ} (w : InfinitePlace K) (x : Fin n → ℤ) :
    infiniteNorm_1 w (fun i => (x i : K)) = integer_vector_height x := by
  unfold infiniteNorm_1 integer_vector_height
  simp only [infinite_place_int_cast_1]

theorem finprod_le_one {α : Type} {g : α → ℝ} (h0 : ∀ a, 0 ≤ g a)
    (h1 : ∀ a, g a ≤ 1) : ∏ᶠ a, g a ≤ 1 := by
  by_cases hs : (Function.mulSupport g).Finite
  · rw [finprod_eq_prod g hs]
    exact Finset.prod_le_one₀ (fun a _ => h0 a) (fun a _ => h1 a)
  · rw [finprod_of_infinite_mulSupport hs]

theorem integer_vector_height_bound {n : ℕ} (x : Fin n → ℤ) :
    relativeLogHeight_1 (fun i => (x i : K)) ≤ integer_vector_height x ^ Module.finrank ℚ K := by
  have hS : 0 ≤ integer_vector_height x := Real.iSup_nonneg fun i => abs_nonneg _
  have hfin : ∏ᶠ v : FinitePlace K, finite_place_vector_value v (fun i => (x i : K)) ≤ 1 :=
    finprod_le_one (fun v => Real.iSup_nonneg fun i => finite_place_nonneg v _)
      fun v => Real.iSup_le (fun i => finite_place_int_cast_le_one_2 v (x i)) zero_le_one
  have hinf : ∏ w : InfinitePlace K, infiniteNorm_1 w (fun i => (x i : K)) ^ w.mult =
      integer_vector_height x ^ Module.finrank ℚ K := by
    simp only [infinite_norm_int_cast]
    rw [Finset.prod_pow_eq_pow_sum, InfinitePlace.sum_mult_eq]
  unfold relativeLogHeight_1
  rw [hinf]
  exact mul_le_of_le_one_right (pow_nonneg hS _) hfin

theorem relative_height_eq_mul_height_2 {n : ℕ} {x : Fin n → K} (hx : x ≠ 0) :
    relativeLogHeight_1 x = Height.mulHeight x := by
  rw [NumberField.mulHeight_eq hx]
  rfl

theorem mul_height_append_neg {ι : Type} [Finite ι] {x : ι → K} (hx : x ≠ 0) :
    Height.mulHeight (Sum.elim x (-x)) = Height.mulHeight x := by
  obtain ⟨i, hi⟩ := Function.ne_iff.mp hx
  have : Nonempty ι := ⟨i⟩
  have hx' : Sum.elim x (-x) ≠ 0 := Function.ne_iff.mpr ⟨.inl i, by simpa using hi⟩
  rw [Height.mulHeight_eq hx, Height.mulHeight_eq hx']
  have H (v : AbsoluteValue K ℝ) : ⨆ j, v (Sum.elim x (-x) j) = ⨆ i, v (x i) := by
    refine le_antisymm (ciSup_le fun j => ?_)
      (ciSup_le fun i => Finite.le_ciSup_of_le (Sum.inl i) le_rfl)
    cases j with
    | inl i => exact Finite.le_ciSup_of_le i le_rfl
    | inr i => simpa using Finite.le_ciSup_of_le (f := fun i => v (x i)) i le_rfl
  congr <;> ext1 v
  · exact H v
  · exact H v.val

theorem exists_galois_embedding_transport (M : Type) [Field M] [NumberField M] [IsGalois ℚ M]
    (φ τ : M →+* ℂ) : ∃ g : M ≃ₐ[ℚ] M, ∀ a, φ (g a) = τ a := by
  let Φ : (M ≃ₐ[ℚ] M) → (M →+* ℂ) := fun g => φ.comp (g : M →+* M)
  have hinj : Function.Injective Φ := by
    intro g₁ g₂ h
    ext a
    exact φ.injective (by simpa [Φ] using RingHom.congr_fun h a)
  have hcard : Nat.card (M ≃ₐ[ℚ] M) = Nat.card (M →+* ℂ) := by
    rw [IsGalois.card_aut_eq_finrank, Nat.card_eq_fintype_card, NumberField.Embeddings.card]
  obtain ⟨g, hg⟩ := ((Nat.bijective_iff_injective_and_card Φ).mpr ⟨hinj, hcard⟩).2 τ
  exact ⟨g, fun a => by simpa [Φ] using RingHom.congr_fun hg a⟩

theorem exists_orthogonal_height_le {n : ℕ} (hn : 2 ≤ n) {x : Fin n → K} (hx : x ≠ 0) :
    ∃ y : Fin n → K, y ≠ 0 ∧ y ⬝ᵥ x = 0 ∧ affineHeight_1 y ≤ affineHeight_1 x := by
  obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp hx
  have : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.mpr hn
  obtain ⟨j₀, degree_budget⟩ := exists_ne i₀
  let X : (Fin n ⊕ Fin n) ⊕ Unit → K := Sum.elim (Sum.elim x (-x)) 0
  let φ : Fin n → (Fin n ⊕ Fin n) ⊕ Unit := fun k =>
    if k = i₀ then .inl (.inl j₀) else if k = j₀ then .inl (.inr i₀) else .inr ()
  let u : Fin n → K := Pi.single i₀ (x j₀) - Pi.single j₀ (x i₀)
  have hu : u = X ∘ φ := by
    funext k
    simp only [u]
    by_cases h1 : k = i₀
    · rw [h1]
      have hφ : φ i₀ = .inl (.inl j₀) := by simp [φ]
      rw [Function.comp_apply, hφ, Pi.sub_apply, Pi.single_eq_same,
        Pi.single_eq_of_ne degree_budget.symm, sub_zero]
      rfl
    · by_cases h2 : k = j₀
      · rw [h2]
        have hφ : φ j₀ = .inl (.inr i₀) := by simp [φ, degree_budget]
        rw [Function.comp_apply, hφ, Pi.sub_apply, Pi.single_eq_same,
          Pi.single_eq_of_ne degree_budget, zero_sub]
        rfl
      · have hφ : φ k = .inr () := by simp [φ, h1, h2]
        rw [Function.comp_apply, hφ, Pi.sub_apply, Pi.single_eq_of_ne h1,
          Pi.single_eq_of_ne h2, sub_zero]
        rfl
  have hu0 : u ≠ 0 := by
    intro h
    have h2 := congrFun h j₀
    simp [u, degree_budget] at h2
    exact hi₀ h2
  refine ⟨u, hu0, ?_, ?_⟩
  · simp only [u]
    rw [sub_dotProduct, single_dotProduct, single_dotProduct]
    ring
  · have hmul : Height.mulHeight u ≤ Height.mulHeight x := by
      rw [hu]
      calc Height.mulHeight (X ∘ φ) ≤ Height.mulHeight X := Height.mulHeight_comp_le φ X
        _ = Height.mulHeight (Sum.elim x (-x)) := Height.mulHeight_sumElim_zero_eq _
        _ = Height.mulHeight x := mul_height_append_neg hx
    unfold affineHeight_1
    rw [relative_height_eq_mul_height_2 hu0, relative_height_eq_mul_height_2 hx]
    exact div_le_div_of_nonneg_right (Real.log_le_log (Height.mulHeight_pos _) hmul)
      (Nat.cast_nonneg _)

theorem linear_height_bound_trans (A : ℕ → ℕ → ℕ → ℕ → ℕ) (C : ℕ → ℕ) (n R d t e : ℕ)
    (he : e ≤ d.factorial)
    {mem_span_bounded_kernel_vectors hy hL' hL matrix_family_regular_at FieldPredicateClosure : ℝ} (hz : mem_span_bounded_kernel_vectors ≤ e * hy + Real.log e)
    (hyh : hy ≤ A n (R * e) e t * (1 + hL' + matrix_family_regular_at)) (h_le_1216 : hL' ≤ hL) (h_lt_1178 : 0 ≤ hL')
    (h_arg_12080 : 0 ≤ matrix_family_regular_at) (h_loc_17611 : matrix_family_regular_at ≤ C d * (1 + FieldPredicateClosure)) (hDF : 0 ≤ FieldPredicateClosure) :
    mem_span_bounded_kernel_vectors ≤ add_le_pow_add_succ A C n R d t * (1 + hL + FieldPredicateClosure) := by
  have h_lt_325 : 0 ≤ hL := h_lt_1178.trans h_le_1216
  have analytic_geometry : (0 : ℝ) ≤ C d := Nat.cast_nonneg _
  have hB1 : 1 ≤ 1 + hL + FieldPredicateClosure := by linarith
  have h_le_1659 : 0 ≤ 1 + hL' + matrix_family_regular_at := by linarith
  have h_le_41 : 1 + hL' + matrix_family_regular_at ≤ ((C d : ℝ) + 1) * (1 + hL + FieldPredicateClosure) := by
    nlinarith [mul_nonneg analytic_geometry h_lt_325]
  have he1 : (e : ℝ) ≤ d.factorial := by exact_mod_cast he
  have he0 : (0 : ℝ) ≤ e := Nat.cast_nonneg _
  have h_loc_241 : (A n (R * e) e t : ℝ) ≤
      ∑ e' ∈ Finset.range (d.factorial + 1), (A n (R * e') e' t : ℝ) :=
    Finset.single_le_sum (f := fun e' => (A n (R * e') e' t : ℝ)) (fun i _ => by positivity)
      (Finset.mem_range.mpr (Nat.lt_succ_of_le he))
  have h_loc_544 : (0 : ℝ) ≤ ∑ e' ∈ Finset.range (d.factorial + 1), (A n (R * e') e' t : ℝ) :=
    Finset.sum_nonneg fun i _ => by positivity
  have h_le_6572 : (0 : ℝ) ≤ d.factorial := Nat.cast_nonneg _
  have exists_square_parameter_configuration : (e : ℝ) * hy ≤ (d.factorial : ℝ) *
      ((∑ e' ∈ Finset.range (d.factorial + 1), (A n (R * e') e' t : ℝ)) *
        (((C d : ℝ) + 1) * (1 + hL + FieldPredicateClosure))) := by
    calc (e : ℝ) * hy ≤ (e : ℝ) * ((A n (R * e) e t : ℝ) * (1 + hL' + matrix_family_regular_at)) :=
          mul_le_mul_of_nonneg_left hyh he0
      _ ≤ _ := mul_le_mul he1 (mul_le_mul h_loc_241 h_le_41 h_le_1659 h_loc_544)
          (mul_nonneg (by positivity) h_le_1659) h_le_6572
  have exh_100 : Real.log e ≤ (d.factorial : ℝ) * (1 + hL + FieldPredicateClosure) := by
    calc Real.log e ≤ e := Real.log_le_self he0
      _ ≤ d.factorial := he1
      _ ≤ (d.factorial : ℝ) * (1 + hL + FieldPredicateClosure) := le_mul_of_one_le_right h_le_6572 hB1
  have hq : ((add_le_pow_add_succ A C n R d t : ℕ) : ℝ) = (d.factorial : ℝ) * ((C d : ℝ) + 1) *
      (∑ e' ∈ Finset.range (d.factorial + 1), (A n (R * e') e' t : ℝ)) + d.factorial + 1 := by
    unfold add_le_pow_add_succ
    push_cast
    ring
  rw [hq]
  calc mem_span_bounded_kernel_vectors ≤ (e : ℝ) * hy + Real.log e := hz
    _ ≤ (d.factorial : ℝ) *
          ((∑ e' ∈ Finset.range (d.factorial + 1), (A n (R * e') e' t : ℝ)) *
            (((C d : ℝ) + 1) * (1 + hL + FieldPredicateClosure))) + (d.factorial : ℝ) * (1 + hL + FieldPredicateClosure) :=
        add_le_add exists_square_parameter_configuration exh_100
    _ ≤ (d.factorial : ℝ) *
          ((∑ e' ∈ Finset.range (d.factorial + 1), (A n (R * e') e' t : ℝ)) *
            (((C d : ℝ) + 1) * (1 + hL + FieldPredicateClosure))) + (d.factorial : ℝ) * (1 + hL + FieldPredicateClosure) +
          (1 + hL + FieldPredicateClosure) := le_add_of_nonneg_right (zero_le_one.trans hB1)
    _ = _ := by ring

end InfinitePlacePowers

open InfinitePlacePowers in
theorem number_field_abs_val_bound : absolute_value_condition_81 := by
  intro A C hNF h_loc_22745 h_exists_155 h_arg_1380 h_loc_8922 n R d t hn F _ _ hF σ L f h_loc_6367 x hx hP _
  obtain ⟨M, _, _, _, ι, τ, hτ, exists_weighted_homogeneous_monic_relation, hdisc⟩ := h_loc_22745 d F hF σ
  obtain ⟨e, he⟩ : ∃ e, Module.finrank ℚ M = e := ⟨_, rfl⟩
  rw [he] at exists_weighted_homogeneous_monic_relation
  have hτ' : ∀ a, τ (ι a) = σ a := fun a => by rw [← hτ]; rfl
  have h_le_2458 : Fintype.card (M ≃ₐ[ℚ] M) = e := by
    rw [Fintype.card_eq_nat_card, IsGalois.card_aut_eq_finrank, he]
  let P : Fin R × (M ≃ₐ[ℚ] M) ≃ Fin (R * e) :=
    (Equiv.prodCongr (Equiv.refl _) (Fintype.equivFinOfCardEq h_le_2458)).trans finProdFinEquiv
  let L' : Fin (R * e) → Fin n → M := fun k j => (P.symm k).2 (ι (L (P.symm k).1 j))
  have hL' : ∀ r g, L' (P (r, g)) = fun j => g (ι (L r j)) := by
    intro r g
    funext j
    simp [L']
  choose exists_simultaneous_valuation_decomposition h_loc_18451 using fun w : InfinitePlace M => exists_galois_embedding_transport M w.embedding τ
  let h_loc_6440 : InfinitePlace M → Fin n → Fin (R * e) := fun w i => P (f i, exists_simultaneous_valuation_decomposition w)
  let arithmetic_parameter_bound_3 : FinitePlace M → Fin n → Fin (R * e) := fun _ i => P (f i, 1)
  let xM : Fin n → M := fun i => (x i : M)
  obtain ⟨i₀, hi₀⟩ : ∃ i, x i ≠ 0 := by
    by_contra h
    push Not at h
    exact hx (funext h)
  have h_loc_19113 : xM ≠ 0 := fun h => hi₀ (by simpa [xM] using congrFun h i₀)
  have h_loc_9818 : Fra_100 L' ∅ h_loc_6440 arithmetic_parameter_bound_3 := by
    refine ⟨fun w => ?_, fun v wed_100 => by simp at wed_100⟩
    have height_bihomogeneous_le : (fun i => L' (h_loc_6440 w i)) =
        (((exists_simultaneous_valuation_decomposition w : M →+* M).comp ι).mapMatrix (Matrix.of fun i j => L (f i) j)).row := by
      funext i j
      simp [h_loc_6440, hL', Matrix.row]
    rw [height_bihomogeneous_le, Matrix.linearIndependent_rows_iff_isUnit, Matrix.isUnit_iff_isUnit_det,
      ← RingHom.map_det]
    apply IsUnit.map
    rw [← Matrix.isUnit_iff_isUnit_det]
    exact Matrix.linearIndependent_rows_iff_isUnit.mp h_loc_6367
  have com_102 : ∀ (w : InfinitePlace M) (i : Fin n),
      w (L' (h_loc_6440 w i) ⬝ᵥ xM) = ‖∑ j : Fin n, σ (L (f i) j) * (x j : ℂ)‖ := by
    intro w i
    rw [← InfinitePlace.norm_embedding_eq, show h_loc_6440 w i = P (f i, exists_simultaneous_valuation_decomposition w) from rfl, hL']
    simp only [dotProduct, xM, map_sum, map_mul, map_intCast, h_loc_18451, hτ']
  have hnI : ∀ w : InfinitePlace M, infiniteNorm_1 w xM = integer_vector_height x := fun w => infinite_norm_int_cast w x
  have hlhs : lhs L' ∅ h_loc_6440 arithmetic_parameter_bound_3 xM =
      (∏ i, ‖∑ j : Fin n, σ (L (f i) j) * (x j : ℂ)‖ / integer_vector_height x) ^ e := by
    unfold lhs
    rw [Finset.prod_empty, mul_one]
    simp only [com_102, hnI, Finset.prod_pow]
    rw [Finset.prod_pow_eq_pow_sum, InfinitePlace.sum_mult_eq, he]
  have hS1 : 1 ≤ integer_vector_height x := by
    have h1 : (1 : ℝ) ≤ |(x i₀ : ℝ)| := by exact_mod_cast Int.one_le_abs hi₀
    exact h1.trans (by unfold integer_vector_height; exact Finite.le_ciSup_of_le i₀ le_rfl)
  have h_lt_1189 : 0 < integer_vector_height x := one_pos.trans_le hS1
  have h_ne_zero_368 : 0 ≤ ∏ i, ‖∑ j : Fin n, σ (L (f i) j) * (x j : ℂ)‖ / integer_vector_height x :=
    Finset.prod_nonneg fun i _ => div_nonneg (norm_nonneg _) h_lt_1189.le
  have h_mem_608 : ∏ i, ‖∑ j : Fin n, σ (L (f i) j) * (x j : ℂ)‖ / integer_vector_height x ≤
      integer_vector_height x ^ (-((n : ℝ) + 1 / ((t : ℝ) + 1))) := by
    rw [Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      show -((n : ℝ) + 1 / ((t : ℝ) + 1)) = -(1 / ((t : ℝ) + 1)) + -(n : ℝ) by ring,
      Real.rpow_add h_lt_1189, Real.rpow_neg h_lt_1189.le (n : ℝ), Real.rpow_natCast, ← div_eq_mul_inv]
    exact div_le_div_of_nonneg_right hP (pow_nonneg h_lt_1189.le n)
  have hrel : relativeLogHeight_1 xM ≤ integer_vector_height x ^ e := by
    have h := integer_vector_height_bound (K := M) x
    rwa [he] at h
  obtain ⟨-, -, hpos, -, -, -, h_loc_14542, -⟩ := number_field_ideal_condition_holds_1
  have h_lt_241 : 0 < relativeLogHeight_1 xM := (hpos M n xM h_loc_19113).1
  have hz : -((n : ℝ) + 1 / ((t : ℝ) + 1)) ≤ 0 := by
    have : (0 : ℝ) ≤ 1 / ((t : ℝ) + 1) := by positivity
    have : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    linarith
  have hineq : lhs L' ∅ h_loc_6440 arithmetic_parameter_bound_3 xM ≤ relativeLogHeight_1 xM ^ (-((n : ℝ) + 1 / ((t : ℝ) + 1))) := by
    rw [hlhs]
    calc _ ≤ (integer_vector_height x ^ (-((n : ℝ) + 1 / ((t : ℝ) + 1)))) ^ e := pow_le_pow_left₀ h_ne_zero_368 h_mem_608 e
      _ = (integer_vector_height x ^ e) ^ (-((n : ℝ) + 1 / ((t : ℝ) + 1))) := by
        rw [← Real.rpow_mul_natCast h_lt_1189.le, ← Real.rpow_natCast_mul h_lt_1189.le, mul_comm]
      _ ≤ _ := Real.rpow_le_rpow_of_nonpos h_lt_241 hrel hz
  obtain ⟨y, hy0, hyx, hyh⟩ : ∃ y : Fin n → M, y ≠ 0 ∧ y ⬝ᵥ xM = 0 ∧
      affineHeight_1 y ≤ (A n (R * e) e t : ℝ) * transfer_derivation_bounds L' ∅ := by
    by_cases h_mem_2233 : (A n (R * e) e t : ℝ) * transfer_derivation_bounds L' ∅ < affineHeight_1 xM
    · exact hNF n (R * e) e t hn M he L' ∅ h_loc_6440 arithmetic_parameter_bound_3 h_loc_9818 xM h_loc_19113 hineq h_mem_2233
    · push Not at h_mem_2233
      obtain ⟨u, hu0, h_loc_24253, h_loc_16036⟩ := exists_orthogonal_height_le hn h_loc_19113
      exact ⟨u, hu0, h_loc_24253, h_loc_16036.trans h_mem_2233⟩
  obtain ⟨z, h_loc_8439, hzx, h_loc_13440⟩ := h_loc_8922 M n x y hy0 hyx
  refine ⟨z, h_loc_8439, hzx, ?_⟩
  rw [he] at h_loc_13440
  have h_loc_21975 : ∀ k, formHeight_1 (L' k) = formHeight_1 (L (P.symm k).1) := by
    intro k
    unfold formHeight_1
    have hc : (Fin.cons 1 (L' k) : Fin (n + 1) → M) =
        fun i => (P.symm k).2.toRingEquiv (ι ((Fin.cons 1 (L (P.symm k).1) : Fin (n + 1) → F)
            i)) := by
      funext i
      rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨j, rfl⟩ <;> simp [L']
    rw [hc]
    exact (h_arg_1380 M (P.symm k).2.toRingEquiv (n + 1)
      fun i => ι ((Fin.cons 1 (L (P.symm k).1) : Fin (n + 1) → F) i)).trans
      (h_exists_155 F M ι (n + 1) (Fin.cons 1 (L (P.symm k).1)))
  have h_le_1216 : listHeight_1 L' ≤ listHeight_1 L := by
    have h0 := (h_loc_14542 F n R L ∅).2.2.1
    unfold listHeight_1 at h0 ⊢
    exact Real.iSup_le (fun k => (h_loc_21975 k).le.trans
      (Finite.le_ciSup_of_le (P.symm k).1 le_rfl)) h0
  have h_lt_1178 : 0 ≤ listHeight_1 L' := (h_loc_14542 M n (R * e) L' ∅).2.2.1
  have h_loc_12741 : transfer_derivation_bounds L' ∅ = 1 + listHeight_1 L' + Real.log |(discr M : ℝ)| := by
    unfold transfer_derivation_bounds finite_place_finset_weight
    rw [Finset.prod_empty, Real.log_one, add_zero]
  rw [h_loc_12741] at hyh
  exact linear_height_bound_trans A C n R d t e exists_weighted_homogeneous_monic_relation h_loc_13440 hyh h_le_1216 h_lt_1178 (h_loc_14542 M n (R * e) L' ∅).1 hdisc
    (h_loc_14542 F n R L ∅).1

end ExplicitBounds_1.EffectiveSubspace_1
