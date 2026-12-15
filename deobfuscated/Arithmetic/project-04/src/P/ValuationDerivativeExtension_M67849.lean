import P.ExistsRightInverseMinorBound_M05259
import P.ExistsExponentialCountingParameters_M28784

noncomputable section

open MvPolynomial w_arith.V.SchemeSetting_1

namespace w_arith.PolynomialLinearAlgebra_1.Cone
open DenseRationalPlaceSystem
open Hyperbolic_1 (Dominates_1)

variable {k K : Type} [Field k] [Field K] [Algebra k K]

private def chart_prime_subalgebra (A : Subalgebra k K) (q : PrimeSpectrum A) : Subalgebra k K where
  carrier := localization_at_prime_1 A q
  mul_mem' := by
    rintro x x' ⟨s, hs, h⟩ ⟨s', hs', h'⟩
    refine ⟨s * s', fun hm => (q.isPrime.mem_or_mem hm).elim hs hs', ?_⟩
    have e : ((s * s' : A) : K) * (x * x') = ((s : K) * x) * ((s' : K) * x') := by push_cast; ring
    rw [e]
    exact A.mul_mem h h'
  add_mem' := by
    rintro x x' ⟨s, hs, h⟩ ⟨s', hs', h'⟩
    refine ⟨s * s', fun hm => (q.isPrime.mem_or_mem hm).elim hs hs', ?_⟩
    have e : ((s * s' : A) : K) * (x + x') = (s' : K) * ((s : K) * x) + (s : K) * ((s' : K) * x') := by
      push_cast; ring
    rw [e]
    exact A.add_mem (A.mul_mem s'.2 h) (A.mul_mem s.2 h')
  algebraMap_mem' r :=
    ⟨1, fun h => q.isPrime.ne_top ((Ideal.eq_top_iff_one _).mpr h), by simp⟩

private lemma mem_localization_of_mem {A : Subalgebra k K} {q : PrimeSpectrum A} {x : K} (hx : x ∈ A) :
    x ∈ chart_prime_subalgebra A q :=
  ⟨1, fun h => q.isPrime.ne_top ((Ideal.eq_top_iff_one _).mpr h), by simpa using hx⟩

private lemma valuation_center_conditions {A : Subalgebra k K} {q : PrimeSpectrum A}
    (hq : q.asIdeal.IsMaximal) :
    ∃ O : ValuationSubring K, (∀ x ∈ A, x ∈ O) ∧ (∀ r : A, r ∈ q.asIdeal → O.valuation (r : K) < 1) ∧
      ∀ s : A, s ∉ q.asIdeal → O.valuation (s : K) = 1 := by
  obtain ⟨O, hle, hI⟩ := Ideal.image_subset_nonunits_valuationSubring (A := A.toSubring)
    (q.asIdeal : Ideal A) hq.ne_top
  have hA : ∀ x ∈ A, x ∈ O := fun x hx => hle hx
  have hlt : ∀ r : A, r ∈ q.asIdeal → O.valuation (r : K) < 1 := fun r hr =>
    (ValuationSubring.mem_nonunits_iff (A := O)).mp (hI ⟨r, hr, rfl⟩)
  refine ⟨O, hA, hlt, fun s hs => ?_⟩
  by_contra eva_108
  have h_lt_299 : O.valuation (s : K) < 1 := lt_of_le_of_ne ((O.valuation_le_one_iff _).mpr (hA _ s.2)) eva_108
  obtain ⟨y, i, hi, hyi⟩ := hq.exists_inv hs
  have h1 : O.valuation ((y * s : A) : K) < 1 := by
    push_cast
    rw [map_mul]
    exact lt_of_le_of_lt (mul_le_of_le_one_left zero_le ((O.valuation_le_one_iff _).mpr (hA _ y.2))) h_lt_299
  have h2 := Valuation.map_add_lt _ h1 (hlt i hi)
  rw [← Subalgebra.coe_add, hyi] at h2
  simp at h2

private def equiv_fin_with_basepoint {ι : Type} [Fintype ι] [DecidableEq ι] (i₀ : ι) : Fin (Fintype.card ι - 1 + 1) ≃ ι :=
  let e := (finCongr (Nat.sub_add_cancel (Fintype.card_pos_iff.mpr ⟨i₀⟩))).trans (Fintype.equivFin ι).symm
  e.trans (Equiv.swap (e 0) i₀)

private lemma distinguished_index_zero {ι : Type} [Fintype ι] [DecidableEq ι] (i₀ : ι) : equiv_fin_with_basepoint i₀ 0 = i₀ := by
  simp [equiv_fin_with_basepoint]

private def projective_image_of_generating_ratios {ι : Type} [Fintype ι] [DecidableEq ι] (f : ι → K) (i₀ : ι) (hf : ∀ i, f i ≠ 0)
    (hgen : IntermediateField.adjoin k (Set.range fun i => f i / f i₀) = ⊤) : ProjectiveImageCriterion k K where
  M := Fintype.card ι - 1
  x j := f (equiv_fin_with_basepoint i₀ j) / f i₀
  x_zero := by simp [distinguished_index_zero, div_self (hf i₀)]
  x_ne j := div_ne_zero (hf _) (hf i₀)
  integral_comparison_eq := by
    rw [← hgen]
    congr 1
    ext y
    constructor
    · rintro ⟨j, rfl⟩; exact ⟨_, rfl⟩
    · rintro ⟨i, rfl⟩; exact ⟨(equiv_fin_with_basepoint i₀).symm i, by simp⟩

private lemma prod_update_div_prod {m : ℕ} (α : Fin m → K) (hα : ∀ s, α s ≠ 0) (s : Fin m) (t : K) :
    (∏ s', Function.update α s t s') / ∏ s', α s' = t / α s := by
  rw [← Finset.prod_div_distrib, Finset.prod_eq_single s]
  · simp
  · intro s' _ hs'
    rw [Function.update_of_ne hs', div_self (hα s')]
  · simp

private lemma valuation_localization_of_center {A : Subalgebra k K} {q : PrimeSpectrum A} {O : ValuationSubring K}
    (hlt : ∀ r : A, r ∈ q.asIdeal → O.valuation (r : K) < 1)
    (hu : ∀ s : A, s ∉ q.asIdeal → O.valuation (s : K) = 1) {t : K}
    (ht : t ∈ chart_prime_subalgebra A q) (ht' : t⁻¹ ∈ O) (h0 : t ≠ 0) : t⁻¹ ∈ chart_prime_subalgebra A q := by
  obtain ⟨s, hs, hst⟩ := ht
  have wed_100 : 1 ≤ O.valuation t := by
    have h1 : O.valuation t * O.valuation t⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel₀ h0, map_one]
    calc (1 : _) = O.valuation t * O.valuation t⁻¹ := h1.symm
      _ ≤ O.valuation t := mul_le_of_le_one_right zero_le ((O.valuation_le_one_iff _).mpr ht')
  refine ⟨⟨(s : K) * t, hst⟩, fun hq => ?_, ?_⟩
  · have h := hlt _ hq
    simp only [map_mul, hu s hs, one_mul] at h
    exact absurd wed_100 (not_le.mpr h)
  · show (s : K) * t * t⁻¹ ∈ A
    rw [mul_inv_cancel_right₀ h0]
    exact s.2

theorem valuation_derivative_extension : projective_spanning_of_valuation_growth := by
  intro hG k K _ _ _ _ n P ⟨W⟩ trace_bound_of_entry_bounds hP hdom
  classical
  let V : Fin 7 → Finset K := ![Finset.univ.image W.x, (Finset.univ.image (P.w 0)).erase 0,
    (Finset.univ.image (P.w 1)).erase 0, (Finset.univ.image (P.w 2) ∪ Finset.univ.image (P.w 3)).erase 0,
    (Finset.univ.image (P.w 3)).erase 0, (Finset.univ.image (P.w 4)).erase 0,
    insert 1 ((Finset.univ.image (P.w 4)).erase 0)]
  have hV0 : ∀ s, ∀ t ∈ V s, t ≠ 0 := by
    intro s t ht
    fin_cases s <;> simp [V] at ht
    · obtain ⟨a, rfl⟩ := ht; exact W.x_ne a
    all_goals first | exact ht.1 | (rcases ht with rfl | ht; exacts [one_ne_zero, ht.1])
  have mem : ∀ (i : Fin 5) (s : Fin 7), (i, s) ∈ [(0, 1), (1, 2), (2, 3), (3, 3), (3, 4), (4, 5), (4, 6)] →
      ∀ j, P.w i j ≠ 0 → P.w i j ∈ V s := by
    intro i s h j hj
    simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      simp [V, hj]
  have back : ∀ (i : Fin 5) (s : Fin 7), (i, s) ∈ [(0, 1), (1, 2), (3, 4), (4, 5)] →
      ∀ t ∈ V s, ∃ j, P.w i j = t := by
    intro i s h t ht
    simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at h
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp [V] at ht <;> exact ht.2
  have h_exists_214 : ∀ t ∈ V 3, (∃ j, P.w 2 j = t) ∨ ∃ j, P.w 3 j = t := fun t ht => by
    simp [V] at ht
    exact ht.2
  have h_mem_2349 : ∀ t ∈ V 6, t = 1 ∨ ∃ j, P.w 4 j = t := fun t ht => by
    simp [V] at ht
    rcases ht with h | h
    exacts [.inl h, .inr h.2]
  have extend_five_tuple : (1 : K) ∈ V 6 := by simp [V]
  have eva_108 : ∀ s, (V s).Nonempty := by
    intro s
    fin_cases s
    · exact ⟨W.x 0, by simp [V]⟩
    · obtain ⟨j, hj⟩ := hP 0; exact ⟨_, mem 0 1 (by simp) j hj⟩
    · obtain ⟨j, hj⟩ := hP 1; exact ⟨_, mem 1 2 (by simp) j hj⟩
    · obtain ⟨j, hj⟩ := hP 2; exact ⟨_, mem 2 3 (by simp) j hj⟩
    · obtain ⟨j, hj⟩ := hP 3; exact ⟨_, mem 3 4 (by simp) j hj⟩
    · obtain ⟨j, hj⟩ := hP 4; exact ⟨_, mem 4 5 (by simp) j hj⟩
    · exact ⟨1, extend_five_tuple⟩
  have h_loc_12675 : ∀ α ∈ Fintype.piFinset V, ∀ s t, t ∈ V s → Function.update α s t ∈ Fintype.piFinset V := by
    intro α hα s t ht
    rw [Fintype.mem_piFinset] at hα ⊢
    intro s'
    rcases eq_or_ne s' s with rfl | h
    · simpa using ht
    · rw [Function.update_of_ne h]; exact hα s'
  have h_mem_705 : ∀ α ∈ Fintype.piFinset V, ∀ s, α s ≠ 0 := fun α hα s =>
    hV0 s _ (Fintype.mem_piFinset.mp hα s)
  let α₀ : Fin 7 → K := Function.update (fun s => (eva_108 s).choose) 0 1
  have hα₀ : α₀ ∈ Fintype.piFinset V :=
    h_loc_12675 _ (Fintype.mem_piFinset.mpr fun s => (eva_108 s).choose_spec) 0 1 (by simpa [V] using ⟨0, W.x_zero⟩)
  let F : Fintype.piFinset V → K := fun α => ∏ s, α.1 s
  have hF : ∀ α, F α ≠ 0 := fun α => Finset.prod_ne_zero_iff.mpr fun s _ => h_mem_705 α.1 α.2 s
  have hgen : IntermediateField.adjoin k (Set.range fun α => F α / F ⟨α₀, hα₀⟩) = ⊤ := by
    rw [eq_top_iff, ← W.integral_comparison_eq, IntermediateField.adjoin_le_iff]
    rintro _ ⟨a, rfl⟩
    apply IntermediateField.subset_adjoin
    refine ⟨⟨Function.update α₀ 0 (W.x a), h_loc_12675 _ hα₀ 0 _ (by simp [V])⟩, ?_⟩
    simp only [F]
    rw [prod_update_div_prod α₀ (h_mem_705 _ hα₀) 0 (W.x a)]
    simp [α₀]
  let Y₀ := projective_image_of_generating_ratios (k := k) F ⟨α₀, hα₀⟩ hF hgen
  let e := equiv_fin_with_basepoint (⟨α₀, hα₀⟩ : Fintype.piFinset V)
  have hx : ∀ j j', Y₀.x j / Y₀.x j' = F (e j) / F (e j') := fun j j' =>
    div_div_div_cancel_right₀ (hF _) _ _
  let norm_sq_mul_pow_le_sum_of_squares : Fintype.piFinset V → Prop := fun α => α.1 3 ∈ Finset.univ.image (P.w 3)
  let g : Fin (Y₀.M + 1) → MvPolynomial (Fin (Y₀.M + 1)) k := fun j => if norm_sq_mul_pow_le_sum_of_squares (e j) then X j else 0
  have hg : ∀ j, aeval Y₀.x (g j) = if norm_sq_mul_pow_le_sum_of_squares (e j) then Y₀.x j else 0 := by
    intro j; simp only [g]; split_ifs <;> simp
  have hhom : ∀ j, (g j).IsHomogeneous 1 := by
    intro j; simp only [g]; split_ifs
    · exact isHomogeneous_X _ _
    · exact isHomogeneous_zero _ _ _
  have noe_100 : ∀ α (hα : α ∈ Fintype.piFinset V) j (hj : P.w 3 j ≠ 0),
      norm_sq_mul_pow_le_sum_of_squares (e (e.symm ⟨Function.update α 3 (P.w 3 j), h_loc_12675 α hα 3 _ (mem 3 3 (by simp) j hj)⟩)) := by
    intro α hα j hj
    simp [norm_sq_mul_pow_le_sum_of_squares]
  obtain ⟨h_lt_204, h_le_1906⟩ := hP 3
  obtain ⟨Y, hY⟩ := hG.scheme_criterion_1 k K Y₀ n (Y₀.M + 1) 1 g trace_bound_of_entry_bounds hhom
    ⟨e.symm ⟨_, h_loc_12675 _ hα₀ 3 _ (mem 3 3 (by simp) h_lt_204 h_le_1906)⟩, by
      convert Y₀.x_ne (e.symm ⟨_, h_loc_12675 _ hα₀ 3 _ (mem 3 3 (by simp) h_lt_204 h_le_1906)⟩) using 1
      exact (hg _).trans (ite_eq_left (noe_100 _ hα₀ h_lt_204 h_le_1906))⟩
  refine ⟨Y, fun b => ⟨(hY b).1.formallySmooth, fun q hq => ?_⟩⟩
  obtain ⟨b₀, hle, hb⟩ := (hY b).2
  obtain ⟨z, a, l, hz, hlo_136, hgl, height_linear_forms_le, h_loc_3218⟩ := hb q hq
  let S := chart_prime_subalgebra (Y.exists_chart_for_parameter_fiber b) q
  let β : Fin 7 → K := (e b₀).1
  have hβ : ∀ s, β s ∈ V s := Fintype.mem_piFinset.mp (e b₀).2
  have h_ne_zero_507 : ∀ s, β s ≠ 0 := h_mem_705 _ (e b₀).2
  have hsub : ∀ j, F (e j) / F (e b₀) ∈ S := fun j => by
    have h : Y₀.x j / Y₀.x b₀ ∈ S := mem_localization_of_mem (hle (Algebra.subset_adjoin ⟨j, rfl⟩))
    convert h using 1
    exact (hx j b₀).symm
  have h_loc_14439 : ∀ s t, t ∈ V s → t / β s ∈ S := by
    intro s t ht
    have h := hsub (e.symm ⟨Function.update β s t, h_loc_12675 β (e b₀).2 s t ht⟩)
    rwa [Equiv.apply_symm_apply, show F ⟨Function.update β s t, _⟩ / F (e b₀) = t / β s from
      prod_update_div_prod β h_ne_zero_507 s t] at h
  have extended_function_family : ∀ (i : Fin 5) (s : Fin 7), (i, s) ∈ [(0, 1), (1, 2), (2, 3), (3, 3), (3, 4), (4, 5), (4, 6)] →
      ∀ c, c = β s → ∀ j, P.w i j / c ∈ S := by
    intro i s hi c hc j
    by_cases h : P.w i j = 0
    · rw [h, zero_div]; exact S.zero_mem
    · rw [hc]; exact h_loc_14439 s _ (mem i s hi j h)
  obtain ⟨derivation_coordinate_eq_sum, hj1⟩ := back 0 1 (by simp) _ (hβ 1)
  obtain ⟨deriv_eq_sub_base_value, hj2⟩ := back 1 2 (by simp) _ (hβ 2)
  obtain ⟨exi_119, h_loc_12444⟩ := back 3 4 (by simp) _ (hβ 4)
  obtain ⟨exists_affine_fourth_power_repr, h_lt_43⟩ := back 4 5 (by simp) _ (hβ 5)
  have h_le_4175 : P.w 3 exi_119 ≠ 0 := h_loc_12444 ▸ h_ne_zero_507 4
  have h_ne_zero_401 : P.w 4 (exists_affine_fourth_power_repr) ≠ 0 := h_lt_43 ▸ h_ne_zero_507 5
  let m : K := ∏ i, z i ^ a i
  have hm : m ∈ S := Subalgebra.prod_mem _ fun i _ => Subalgebra.pow_mem _ (hz i).1 _
  have h_mem_2264 : ∀ j, norm_sq_mul_pow_le_sum_of_squares (e j) → F (e j) / F (e b₀) / m ∈ S := by
    intro j hj
    have e1 : aeval Y₀.x (g j) / Y₀.x b₀ ^ 1 / m = F (e j) / F (e b₀) / m :=
      congrArg (· / m) ((congrArg₂ (· / ·) ((hg j).trans (ite_eq_left hj)) (pow_one _)).trans (hx j b₀))
    exact (congrArg (fun x => x ∈ S) e1).mp (h_loc_3218 j)
  have hD : P.w 3 exi_119 / β 3 / m ∈ S := by
    have h := h_mem_2264 _ (noe_100 β (e b₀).2 exi_119 h_le_4175)
    rwa [Equiv.apply_symm_apply, show F ⟨Function.update β 3 (P.w 3 exi_119), _⟩ / F (e b₀) = P.w 3 exi_119 / β 3 from
      prod_update_div_prod β h_ne_zero_507 3 _] at h
  have hbl : norm_sq_mul_pow_le_sum_of_squares (e l) := by
    by_contra hn
    exact hgl ((hg l).trans (ite_eq_right hn))
  have hU : m / (P.w 3 exi_119 / β 3) ∈ S := by
    have h_loc_20714 : m / (F (e l) / F (e b₀)) ∈ S := by
      have e1 : m / (aeval Y₀.x (g l) / Y₀.x b₀ ^ 1) = m / (F (e l) / F (e b₀)) :=
        congrArg (m / ·) ((congrArg₂ (· / ·) ((hg l).trans (ite_eq_left hbl)) (pow_one _)).trans (hx l b₀))
      exact (congrArg (fun x => x ∈ S) e1).mp height_linear_forms_le
    let γ : Fin 7 → K := (e l).1
    have hγ : ∀ s, γ s ∈ V s := Fintype.mem_piFinset.mp (e l).2
    obtain ⟨j, hj⟩ : ∃ j, P.w 3 j = γ 3 := by simpa [norm_sq_mul_pow_le_sum_of_squares] using hbl
    have hsplit : F (e l) / F (e b₀) = γ 3 / β 3 * ∏ s ∈ Finset.univ.erase 3, γ s / β s := by
      simp only [F]
      rw [← Finset.prod_div_distrib, ← Finset.mul_prod_erase _ _ (Finset.mem_univ 3)]
    have hr : ∏ s ∈ Finset.univ.erase 3, γ s / β s ∈ S := Subalgebra.prod_mem _ fun s _ => h_loc_14439 s _ (hγ s)
    have hr0 : ∏ s ∈ Finset.univ.erase 3, γ s / β s ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun s _ => div_ne_zero (h_mem_705 _ (e l).2 s) (h_ne_zero_507 s)
    have hj0 : P.w 3 j ≠ 0 := hj ▸ h_mem_705 _ (e l).2 3
    have hu := S.mul_mem (extended_function_family 3 4 (by simp) _ h_loc_12444 j) hr
    have key : m / (P.w 3 exi_119 / β 3) =
        m / (F (e l) / F (e b₀)) * (P.w 3 j / P.w 3 exi_119 * ∏ s ∈ Finset.univ.erase 3, γ s / β s) := by
      rw [hsplit, ← hj]
      field_simp [h_ne_zero_507 3]
    rw [key]
    exact S.mul_mem h_loc_20714 hu
  obtain ⟨exists_square_decomposition_of_quartic, exists_norm_reduction, h_arg_11199, analytic_norm_bound_eq, double_le_scaled_pow⟩ : ∃ exists_square_decomposition_of_quartic, P.w 2 exists_square_decomposition_of_quartic ≠ 0 ∧ (∀ j, P.w 2 j / P.w 2 exists_square_decomposition_of_quartic ∈ S) ∧
      P.w 3 exi_119 / P.w 2 exists_square_decomposition_of_quartic / m ∈ S ∧ m / (P.w 3 exi_119 / P.w 2 exists_square_decomposition_of_quartic) ∈ S := by
    by_cases hB : ∃ eventually_eq_of_equal_invariants, P.w 3 eventually_eq_of_equal_invariants = β 3
    · obtain ⟨eventually_eq_of_equal_invariants, hj0⟩ := hB
      obtain ⟨O, h_diff_76, h_arg_7579, hOu⟩ := valuation_center_conditions (A := Y.exists_chart_for_parameter_fiber b) hq
      have hk : ∀ c : k, algebraMap k K c ∈ O := fun c => h_diff_76 _ ((Y.exists_chart_for_parameter_fiber b).algebraMap_mem c)
      obtain ⟨exists_square_decomposition_of_quartic, exc_100⟩ := hdom exi_119 O hk
      have exists_norm_reduction : P.w 2 exists_square_decomposition_of_quartic ≠ 0 := by
        intro h
        rw [h, map_zero] at exc_100
        exact h_le_4175 ((Valuation.zero_iff _).mp (le_antisymm exc_100 zero_le))
      have h_le_7790 : β 3 / P.w 3 exi_119 ∈ S := by
        rw [← hj0]; exact extended_function_family 3 4 (by simp) _ h_loc_12444 eventually_eq_of_equal_invariants
      have ht : P.w 2 exists_square_decomposition_of_quartic / P.w 3 exi_119 ∈ S := by
        have h := S.mul_mem (h_loc_14439 3 _ (mem 2 3 (by simp) exists_square_decomposition_of_quartic exists_norm_reduction)) h_le_7790
        rwa [show P.w 2 exists_square_decomposition_of_quartic / β 3 * (β 3 / P.w 3 exi_119) = P.w 2 exists_square_decomposition_of_quartic / P.w 3 exi_119 by field_simp [h_ne_zero_507 3]] at h
      have ht' : (P.w 2 exists_square_decomposition_of_quartic / P.w 3 exi_119)⁻¹ ∈ O := by
        rw [inv_div, ← O.valuation_le_one_iff, map_div₀]
        exact div_le_one_of_le₀ exc_100 zero_le
      have hc : P.w 3 exi_119 / P.w 2 exists_square_decomposition_of_quartic ∈ S := by
        have h := valuation_localization_of_center h_arg_7579 hOu ht ht' (div_ne_zero exists_norm_reduction h_le_4175)
        rwa [inv_div] at h
      have h_loc_10182 : 1 / m ∈ S := by
        have h := h_mem_2264 b₀ (Finset.mem_image.mpr ⟨eventually_eq_of_equal_invariants, Finset.mem_univ _, hj0⟩)
        rwa [div_self (hF _)] at h
      refine ⟨exists_square_decomposition_of_quartic, exists_norm_reduction, fun j => ?_, ?_, ?_⟩
      · by_cases h : P.w 2 j = 0
        · rw [h, zero_div]; exact S.zero_mem
        · have h' := S.mul_mem (S.mul_mem (h_loc_14439 3 _ (mem 2 3 (by simp) j h)) h_le_7790) hc
          rwa [show P.w 2 j / β 3 * (β 3 / P.w 3 exi_119) * (P.w 3 exi_119 / P.w 2 exists_square_decomposition_of_quartic) = P.w 2 j / P.w 2 exists_square_decomposition_of_quartic by
            field_simp [h_ne_zero_507 3]] at h'
      · rw [div_eq_mul_one_div (P.w 3 exi_119 / P.w 2 exists_square_decomposition_of_quartic) m]
        exact S.mul_mem hc h_loc_10182
      · rw [div_div_eq_mul_div, mul_div_assoc]
        exact S.mul_mem hm ht
    · obtain ⟨exists_square_decomposition_of_quartic, exc_100⟩ := (h_exists_214 _ (hβ 3)).resolve_right hB
      refine ⟨exists_square_decomposition_of_quartic, exc_100 ▸ h_ne_zero_507 3, extended_function_family 2 3 (by simp) _ exc_100, ?_, ?_⟩
      · rw [exc_100]; exact hD
      · rw [exc_100]; exact hU
  refine ⟨z, a, ![derivation_coordinate_eq_sum, deriv_eq_sub_base_value, exists_square_decomposition_of_quartic, exi_119, exists_affine_fourth_power_repr], ⟨fun i => ⟨(hz i).1, (hz i).2.1⟩, hlo_136, fun i => (hz i).2.2, ?_⟩, ?_⟩
  · have weight_difference_bound : field_tower_derivation_property_of_uniformity (fun j : Fin (0 + 2) => (![0, 1] : Fin (0 + 2) → K) j / ![0, 1] 1) = -1 := by
      have h0 : (Finset.univ : Finset (Fin (0 + 2))).erase 0 = {1} := by ext j; fin_cases j <;> simp
      have h1 : (Finset.univ : Finset (Fin (0 + 2))).erase 1 = {0} := by ext j; fin_cases j <;> simp
      rw [field_tower_derivation_property_of_uniformity, Fin.prod_univ_two, h0, h1]
      simp
    refine ⟨1, by simp, fun j => ?_, ?_, ?_⟩
    · show _ ∈ S
      fin_cases j
      · simp
      · simp
    · show _ ∈ S
      rw [weight_difference_bound]
      simp
    · show _ ∈ S
      rw [weight_difference_bound]
      simp
  · refine ⟨fun i => ?_, ?_, analytic_norm_bound_eq, double_le_scaled_pow⟩
    · fin_cases i
      · exact ⟨hj1 ▸ h_ne_zero_507 1, extended_function_family 0 1 (by simp) _ hj1⟩
      · exact ⟨hj2 ▸ h_ne_zero_507 2, extended_function_family 1 2 (by simp) _ hj2⟩
      · exact ⟨exists_norm_reduction, h_arg_11199⟩
      · exact ⟨h_le_4175, extended_function_family 3 4 (by simp) _ h_loc_12444⟩
      · exact ⟨h_ne_zero_401, extended_function_family 4 5 (by simp) _ h_lt_43⟩
    · show P.w 4 exists_affine_fourth_power_repr ∈ S ∨ (P.w 4 exists_affine_fourth_power_repr)⁻¹ ∈ S
      rcases h_mem_2349 _ (hβ 6) with abv_100 | ⟨p, hp⟩
      · left
        have h := h_loc_14439 6 _ (mem 4 6 (by simp) exists_affine_fourth_power_repr h_ne_zero_401)
        rwa [abv_100, div_one] at h
      · right
        have h := S.mul_mem (h_loc_14439 6 1 extend_five_tuple) (extended_function_family 4 5 (by simp) _ h_lt_43 p)
        rwa [hp, show 1 / β 6 * (β 6 / P.w 4 exists_affine_fourth_power_repr) = (P.w 4 exists_affine_fourth_power_repr)⁻¹ by field_simp [h_ne_zero_507 6]] at h

end w_arith.PolynomialLinearAlgebra_1.Cone
