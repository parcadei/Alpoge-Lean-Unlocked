import P.Algebraic_M91589

noncomputable section

open Set

namespace w_arith.PolynomialLinearAlgebra_1.DenseRationalPlaceSystem

open w_arith.V.SchemeSetting_1
open Hyperbolic_1 (Dominates_1)

variable {k K : Type} [Field k] [Field K] [Algebra k K]

section Products

variable (k) {m : ℕ} (x : Fin m → K)

private def complex_base_fiber_tuple_term (E : ℕ) : Submodule k K :=
  Submodule.span k (range fun f : Fin E → Fin m => ∏ l, x (f l))

private def exists_embedding_tensor_retraction (E : ℕ) {J : Type} (b : J → Fin m) (t : J → K) : (Fin E → Fin m) ⊕ J → K :=
  Sum.elim (fun f => ∏ l, x (f l)) fun j => x (b j) ^ E * t j

variable {k x}

private lemma prod_mem_indexed_complex_term {E : ℕ} (f : Fin E → Fin m) : ∏ l, x (f l) ∈ complex_base_fiber_tuple_term k x E :=
  Submodule.subset_span ⟨f, rfl⟩

private lemma mul_mem_indexed_terms {E F : ℕ} {u v : K} (hu : u ∈ complex_base_fiber_tuple_term k x E)
    (wed_100 : v ∈ complex_base_fiber_tuple_term k x F) : u * v ∈ complex_base_fiber_tuple_term k x (E + F) := by
  have h := Submodule.mul_mem_mul hu wed_100
  rw [complex_base_fiber_tuple_term, complex_base_fiber_tuple_term, Submodule.span_mul_span] at h
  refine Submodule.span_mono ?_ h
  rintro _ ⟨_, ⟨f, rfl⟩, _, ⟨g, rfl⟩, rfl⟩
  exact ⟨Fin.append f g, by simp [Fin.prod_univ_add]⟩

private lemma pow_mem_indexed_term (i : Fin m) (E : ℕ) : x i ^ E ∈ complex_base_fiber_tuple_term k x E := by
  simpa using prod_mem_indexed_complex_term (k := k) (x := x) (fun _ : Fin E => i)

private lemma one_mem_degree_zero : (1 : K) ∈ complex_base_fiber_tuple_term k x 0 := by
  simpa using prod_mem_indexed_complex_term (k := k) (x := x) (Fin.elim0 : Fin 0 → Fin m)

private lemma pow_mul_mem_of_le {i : Fin m} {t : K} {e E : ℕ}
    (h : x i ^ e * t ∈ complex_base_fiber_tuple_term k x e) (hle : e ≤ E) : x i ^ E * t ∈ complex_base_fiber_tuple_term k x E := by
  obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le hle
  have := mul_mem_indexed_terms (pow_mem_indexed_term (k := k) (x := x) i c) h
  rwa [← mul_assoc, ← pow_add, add_comm c e] at this

end Products

private lemma eventually_pow_mul_mem_degree_piece (Y : ProjectiveImageCriterion k K) (b : Fin (Y.M + 1)) {t : K}
    (ht : t ∈ Y.exists_chart_for_parameter_fiber b) : ∃ e, ∀ E, e ≤ E → Y.x b ^ E * t ∈ complex_base_fiber_tuple_term k Y.x E := by
  suffices ∃ e, Y.x b ^ e * t ∈ complex_base_fiber_tuple_term k Y.x e from
    this.imp fun e he E hE => pow_mul_mem_of_le he hE
  rw [ProjectiveImageCriterion.exists_chart_for_parameter_fiber] at ht
  induction ht using Algebra.adjoin_induction with
  | mem u hu =>
    obtain ⟨i, rfl⟩ := hu
    refine ⟨1, ?_⟩
    have h : Y.x b ^ 1 * (Y.x i / Y.x b) = Y.x i ^ 1 := by field_simp [Y.x_ne b]
    rw [h]
    exact pow_mem_indexed_term i 1
  | algebraMap r =>
    refine ⟨0, ?_⟩
    rw [pow_zero, one_mul, Algebra.algebraMap_eq_smul_one]
    exact Submodule.smul_mem _ r one_mem_degree_zero
  | add u v _ _ hu wed_100 =>
    obtain ⟨e, he⟩ := hu
    obtain ⟨e', lie_bracket_eq_zero_of_ne⟩ := wed_100
    refine ⟨e + e', ?_⟩
    rw [mul_add]
    exact add_mem (pow_mul_mem_of_le he (Nat.le_add_right _ _))
      (pow_mul_mem_of_le lie_bracket_eq_zero_of_ne (Nat.le_add_left _ _))
  | mul u v _ _ hu wed_100 =>
    obtain ⟨e, he⟩ := hu
    obtain ⟨e', lie_bracket_eq_zero_of_ne⟩ := wed_100
    refine ⟨e + e', ?_⟩
    convert mul_mem_indexed_terms he lie_bracket_eq_zero_of_ne using 1
    ring

private lemma normalized_aeval_mem_chart_1 (Y : ProjectiveImageCriterion k K) (c : Fin (Y.M + 1)) {E : ℕ} {v : K}
    (wed_100 : v ∈ complex_base_fiber_tuple_term k Y.x E) : v / Y.x c ^ E ∈ Y.exists_chart_for_parameter_fiber c := by
  induction wed_100 using Submodule.span_induction with
  | mem u hu =>
    obtain ⟨f, rfl⟩ := hu
    rw [← Fin.prod_const, ← Finset.prod_div_distrib]
    exact prod_mem fun l _ => Algebra.subset_adjoin ⟨f l, rfl⟩
  | zero => simp
  | add u v _ _ hu wed_100 => rw [add_div]; exact add_mem hu wed_100
  | smul r u _ hu => rw [smul_div_assoc]; exact Subalgebra.smul_mem _ hu r

private lemma localization_bound_dominates_base (A : Subalgebra k K) (s : K) : A ≤ localization_relation_of_weighted_sum_eq_zero A s :=
  fun _ h => Algebra.subset_adjoin (mem_insert_of_mem _ h)

private lemma inv_mem_localization_of_dvd (A : Subalgebra k K) (s : K) : s⁻¹ ∈ localization_relation_of_weighted_sum_eq_zero A s :=
  Algebra.subset_adjoin (mem_insert _ _)

private lemma adjoin_normalized_chart_coordinates (Y : ProjectiveImageCriterion k K) {E : ℕ} {J : Type} (b : J → Fin (Y.M + 1))
    (t : J → K) (exists_weighted_homogeneous_monic_relation : ∀ j, Y.x (b j) ^ E * t j ∈ complex_base_fiber_tuple_term k Y.x E) (j : J) (integral_polynomial_relation_holds : t j ≠ 0) :
    Algebra.adjoin k (range fun i => exists_embedding_tensor_retraction Y.x (E + 1) b t i / exists_embedding_tensor_retraction Y.x (E + 1) b t (Sum.inr j)) =
      localization_relation_of_weighted_sum_eq_zero (Y.exists_chart_for_parameter_fiber (b j)) (t j) := by
  set σ := exists_embedding_tensor_retraction Y.x (E + 1) b t (Sum.inr j)
  have hσ : σ = Y.x (b j) ^ (E + 1) * t j := rfl
  apply le_antisymm
  · rw [Algebra.adjoin_le_iff]
    rintro _ ⟨i, rfl⟩
    have key : ∀ v ∈ complex_base_fiber_tuple_term k Y.x (E + 1), v / σ ∈ localization_relation_of_weighted_sum_eq_zero (Y.exists_chart_for_parameter_fiber (b j)) (t j) := by
      intro v wed_100
      rw [hσ, div_mul_eq_div_div, div_eq_mul_inv (v / _)]
      exact mul_mem (localization_bound_dominates_base _ _ (normalized_aeval_mem_chart_1 Y (b j) wed_100)) (inv_mem_localization_of_dvd _ _)
    rcases i with f | j'
    · exact key _ (prod_mem_indexed_complex_term _)
    · exact key _ (pow_mul_mem_of_le (exists_weighted_homogeneous_monic_relation j') (Nat.le_succ E))
  · set R := Algebra.adjoin k (range fun i => exists_embedding_tensor_retraction Y.x (E + 1) b t i / σ)
    have key : ∀ v ∈ complex_base_fiber_tuple_term k Y.x (E + 1), v / σ ∈ R := by
      intro v wed_100
      induction wed_100 using Submodule.span_induction with
      | mem u hu =>
        obtain ⟨f, rfl⟩ := hu
        exact Algebra.subset_adjoin ⟨Sum.inl f, rfl⟩
      | zero => simp
      | add u v _ _ hu wed_100 => rw [add_div]; exact add_mem hu wed_100
      | smul r u _ hu => rw [smul_div_assoc]; exact Subalgebra.smul_mem _ hu r
    have h_loc_84 : Y.exists_chart_for_parameter_fiber (b j) ≤ R := by
      rw [ProjectiveImageCriterion.exists_chart_for_parameter_fiber, Algebra.adjoin_le_iff]
      rintro _ ⟨i, rfl⟩
      have h := key _ (add_comm E 1 ▸ mul_mem_indexed_terms (pow_mem_indexed_term (k := k) i 1) (exists_weighted_homogeneous_monic_relation j))
      have e : Y.x i ^ 1 * (Y.x (b j) ^ E * t j) / σ = Y.x i / Y.x (b j) := by
        rw [hσ]
        field_simp [Y.x_ne (b j), integral_polynomial_relation_holds]
        ring
      rwa [e] at h
    rw [localization_relation_of_weighted_sum_eq_zero, Algebra.adjoin_le_iff]
    rintro _ (rfl | hu)
    · have e : Y.x (b j) ^ (E + 1) / σ = (t j)⁻¹ := by
        rw [hσ]
        field_simp [Y.x_ne (b j), integral_polynomial_relation_holds]
      have h := key _ (pow_mem_indexed_term (k := k) (b j) (E + 1))
      rwa [e] at h
    · exact h_loc_84 hu

private lemma valuation_le_of_div_mem_1 (O : ValuationSubring K) {u v : K} (wed_100 : v ≠ 0)
    (h : u / v ∈ O) : O.valuation u ≤ O.valuation v := by
  have h1 := (O.valuation_le_one_iff _).2 h
  calc O.valuation u = O.valuation (u / v) * O.valuation v := by
        rw [← map_mul, div_mul_cancel₀ _ wed_100]
    _ ≤ 1 * O.valuation v := mul_le_mul_left h1 _
    _ = O.valuation v := one_mul _

private lemma exists_localized_chart_in_valuation_subring (Y : ProjectiveImageCriterion k K) (F : ∀ b, Finset (Y.exists_chart_for_parameter_fiber b))
    (hF : ∀ b, Ideal.span (F b : Set (Y.exists_chart_for_parameter_fiber b)) = ⊤) (O : ValuationSubring K)
    (hO : ∀ a : k, algebraMap k K a ∈ O) : ∃ b, ∃ t ∈ F b, ∀ u ∈ localization_relation_of_weighted_sum_eq_zero (Y.exists_chart_for_parameter_fiber b) t, u ∈ O := by
  obtain ⟨c, -, hc⟩ := Finset.exists_max_image Finset.univ (fun i => O.valuation (Y.x i))
    Finset.univ_nonempty
  let O' : Subalgebra k K := { O.toSubring with algebraMap_mem' := hO }
  have h_loc_84 : Y.exists_chart_for_parameter_fiber c ≤ O' := by
    rw [ProjectiveImageCriterion.exists_chart_for_parameter_fiber, Algebra.adjoin_le_iff]
    rintro _ ⟨i, rfl⟩
    show Y.x i / Y.x c ∈ O
    have hc0 : O.valuation (Y.x c) ≠ 0 := (Valuation.ne_zero_iff _).2 (Y.x_ne c)
    rw [← O.valuation_le_one_iff]
    calc O.valuation (Y.x i / Y.x c) = O.valuation (Y.x i) * (O.valuation (Y.x c))⁻¹ := by
          rw [map_div₀, div_eq_mul_inv]
      _ ≤ O.valuation (Y.x c) * (O.valuation (Y.x c))⁻¹ :=
          mul_le_mul_left (hc i (Finset.mem_univ _)) _
      _ = 1 := mul_inv_cancel₀ hc0
  have hunit : ∃ t ∈ F c, O.valuation (t : K) = 1 := by
    by_contra! hno
    let φ : Y.exists_chart_for_parameter_fiber c →+* O :=
      { toFun := fun u => ⟨u, h_loc_84 u.2⟩
        map_one' := rfl
        map_mul' := fun _ _ => rfl
        map_zero' := rfl
        map_add' := fun _ _ => rfl }
    have hle : Ideal.span (F c : Set (Y.exists_chart_for_parameter_fiber c)) ≤ (IsLocalRing.maximalIdeal O).comap φ := by
      rw [Ideal.span_le]
      intro t ht
      show φ t ∈ IsLocalRing.maximalIdeal O
      rw [ValuationSubring.valuation_lt_one_iff]
      exact lt_of_le_of_ne (O.valuation_le_one (φ t)) (hno t ht)
    rw [hF c] at hle
    have h1 : φ 1 ∈ IsLocalRing.maximalIdeal O := hle Submodule.mem_top
    rw [map_one] at h1
    exact (IsLocalRing.maximalIdeal.isMaximal O).ne_top ((Ideal.eq_top_iff_one _).2 h1)
  obtain ⟨t, ht, wed_100⟩ := hunit
  refine ⟨c, t, ht, fun u hu => ?_⟩
  have hle : localization_relation_of_weighted_sum_eq_zero (Y.exists_chart_for_parameter_fiber c) t ≤ O' := by
    rw [localization_relation_of_weighted_sum_eq_zero, Algebra.adjoin_le_iff]
    rintro _ (rfl | hv')
    · show (t : K)⁻¹ ∈ O
      rw [← O.valuation_le_one_iff, map_inv₀, wed_100, inv_one]
    · exact h_loc_84 hv'
  exact hle hu

private lemma exists_equiv_fin_sending_to_zero {ι : Type} [Fintype ι] (i₀ : ι) :
    ∃ (M : ℕ) (τ : ι ≃ Fin (M + 1)), τ i₀ = 0 := by
  have h : Fintype.card ι = Fintype.card ι - 1 + 1 :=
    (Nat.sub_add_cancel (Fintype.card_pos_iff.2 ⟨i₀⟩)).symm
  let τ₀ : ι ≃ Fin (Fintype.card ι - 1 + 1) := (Fintype.equivFin ι).trans (finCongr h)
  exact ⟨_, τ₀.trans (Equiv.swap (τ₀ i₀) 0), by simp⟩

theorem valuation_lifting_condition_holds_2 : valuation_lifting_condition_6 := by
  intro k K _ _ _ Y P hP
  classical
  have htop : ∀ b, Ideal.span {s : Y.exists_chart_for_parameter_fiber b | (s : K) ≠ 0 ∧ P (localization_relation_of_weighted_sum_eq_zero (Y.exists_chart_for_parameter_fiber b) s)} = ⊤ := by
    intro b
    by_contra eva_108
    obtain ⟨q, hq, hle⟩ := Ideal.exists_le_maximal _ eva_108
    obtain ⟨s, hs, hPs⟩ := hP b ⟨q, hq.isPrime⟩ hq
    refine hs (hle (Ideal.subset_span ⟨fun h0 => hs ?_, hPs⟩))
    rw [show s = 0 from Subtype.ext h0]
    exact q.zero_mem
  choose F h_loc_4425 h_le_6933 using fun b => (Ideal.span_eq_top_iff_finite _).1 (htop b)
  choose deg exists_weighted_homogeneous_monic_relation using fun b (t : Y.exists_chart_for_parameter_fiber b) => eventually_pow_mul_mem_degree_piece Y b t.2
  set E := ∑ b, ∑ t ∈ F b, deg b t
  have h_loc_13957 : ∀ b, ∀ t ∈ F b, deg b t ≤ E := fun b t ht =>
    (Finset.single_le_sum (fun _ _ => Nat.zero_le _) ht).trans
      (Finset.single_le_sum (f := fun b => ∑ t ∈ F b, deg b t) (fun _ _ => Nat.zero_le _)
        (Finset.mem_univ b))
  let J := Σ b, {t // t ∈ F b}
  let w := exists_embedding_tensor_retraction Y.x (E + 1) (fun j : J => j.1) fun j => (j.2.1 : K)
  have eva_108 : ∀ j : J, (j.2.1 : K) ≠ 0 := fun j => (h_loc_4425 j.1 j.2.2).1
  have h_loc_12721 : ∀ j : J,
      Algebra.adjoin k (range fun i => w i / w (Sum.inr j)) = localization_relation_of_weighted_sum_eq_zero (Y.exists_chart_for_parameter_fiber j.1) j.2.1 :=
    fun j => adjoin_normalized_chart_coordinates Y _ _ (fun j => exists_weighted_homogeneous_monic_relation _ _ _ (h_loc_13957 _ _ j.2.2)) j (eva_108 j)
  have hσ : ∀ j : J, w (Sum.inr j) ≠ 0 := fun j => mul_ne_zero (pow_ne_zero _ (Y.x_ne _)) (eva_108 j)
  obtain ⟨M', τ, hτ⟩ := exists_equiv_fin_sending_to_zero (ι := (Fin (E + 1) → Fin (Y.M + 1)) ⊕ J)
    (Sum.inl fun _ => 0)
  have h_mem_2368 : ∀ j, τ.symm (τ (Sum.inr j)) = Sum.inr j := fun j => τ.symm_apply_apply _
  refine ⟨M', Fintype.card J, w ∘ τ.symm, fun j => τ (Sum.inr ((Fintype.equivFin J).symm j)),
    ?_, ?_, ?_, ?_⟩
  · rw [Function.comp_apply, ← hτ, τ.symm_apply_apply]
    simp [w, exists_embedding_tensor_retraction, Y.x_zero]
  · have hrange : range (w ∘ τ.symm) = range w := EquivLike.range_comp w τ.symm
    rw [hrange, eq_top_iff, ← Y.integral_comparison_eq]
    refine IntermediateField.adjoin.mono _ _ _ ?_
    rintro _ ⟨i, rfl⟩
    refine ⟨Sum.inl (Fin.cons i fun _ => 0), ?_⟩
    simp [w, exists_embedding_tensor_retraction, Fin.prod_univ_succ, Y.x_zero]
  · intro i O hO
    obtain ⟨b, t, ht, hsub⟩ := exists_localized_chart_in_valuation_subring Y F h_le_6933 O hO
    refine ⟨Fintype.equivFin J ⟨b, t, ht⟩, ?_⟩
    simp only [Function.comp_apply, Equiv.symm_apply_apply, h_mem_2368]
    refine valuation_le_of_div_mem_1 O (hσ _) (hsub _ ?_)
    rw [← h_loc_12721 ⟨b, t, ht⟩]
    exact Algebra.subset_adjoin ⟨τ.symm i, rfl⟩
  · intro j
    simp only [Function.comp_apply, h_mem_2368]
    refine ⟨hσ _, ?_⟩
    have hr : adjoin_ratios_of_span k (w ∘ τ.symm) (w (Sum.inr ((Fintype.equivFin J).symm j))) =
        Algebra.adjoin k (range fun i => w i / w (Sum.inr ((Fintype.equivFin J).symm j))) := by
      rw [adjoin_ratios_of_span]
      congr 1
      exact EquivLike.range_comp (fun i => w i / w (Sum.inr ((Fintype.equivFin J).symm j))) τ.symm
    rw [hr, h_loc_12721]
    exact (h_loc_4425 _ ((Fintype.equivFin J).symm j).2.2).2

end w_arith.PolynomialLinearAlgebra_1.DenseRationalPlaceSystem
