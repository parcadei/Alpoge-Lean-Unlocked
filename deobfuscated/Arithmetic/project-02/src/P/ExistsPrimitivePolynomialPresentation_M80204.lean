module
public import P.PeriodSeriesRelation_M17703
public import P.CoordinateSubsetBaseChange_M21592
public import P.LocalValuationConditionHolds_M48607
public import P.LinearSubstitutionEval_M22872

@[expose] public section

noncomputable section
namespace Corollaries_1.LogCotangent_1
open MvPolynomial w_arith.V.EffectiveForm_1

namespace number_field_finite_place_condition
variable {G : ℕ → ℕ}

abbrev indexed_field_of_algebraic_independent {K : Type} [Field K] [CharZero K] {τ : Type} [Fintype τ] (y : τ → K)
    (h : AlgebraicIndependent ℚ y) : FinitelyIndexedField := ⟨K, τ, y, h⟩

theorem base_change_compatibility_pair (hT : GrowthDualityHypotheses G) (hG : Num_100 G) {S : SmoothHomogeneousPresentation} {g : ℕ} {θ : S.k} (hA : S.number_field_parameter_condition g θ)
    {p q : S.G.FieldValuedPoint S.E} {x y : Fin (S.r + 1) → S.E} {b b' : Fin (S.r + 1)} (hp : p.BaseChangeCompatibility x) (hq : q.BaseChangeCompatibility y)
    (hxb : x b ≠ 0) (hyb : y b' ≠ 0) {d₀ : MvPolynomial (Fin (S.r + 1) ⊕ Fin (S.r + 1)) S.k}
    (hd₀ : d₀ ∈ homogeneous_relations S) (ha : aeval (Sum.elim x y) d₀ ≠ 0) :
    ∃ P : MvPolynomial (relation_family S (homogeneous_relations S)) ℤ, (((2 ^ G (G (G^[8] g))).factorial : ℕ) : S.E) =
      aeval (Sum.elim x y) d₀ * aeval (exists_finite_bihomogeneous_relations S θ (homogeneous_relations S) x y b b' (aeval (Sum.elim x y) d₀)) P := by
  classical
  obtain ⟨hS, hΛ, K₀, _, _, _, _, Z, h_loc_18639, ζ, T₀, int_109, hloc⟩ := hA
  obtain ⟨_, hD, hL⟩ := hS
  obtain ⟨hθ, ⟨μ, hμ0, h_loc_15469, h_loc_16723⟩, -, hr, -, -, -, -⟩ := hD
  obtain ⟨K₂, _, _, _, _, i, i', s, s', hind, hgen⟩ := coordinate_subset_base_change S hloc int_109.2.1 int_109.2.2.1
  have h_mem_1387 := (normalized_valuation_condition_2.witt_specialization_of_surjective S hloc S.E p).local_factor_congruence int_109.2.1 hp hxb
  have h_loc_1700 := (normalized_valuation_condition_2.witt_specialization_of_surjective S hloc S.E q).local_factor_congruence int_109.2.1 hq hyb
  obtain ⟨h_loc_25062, h_mem_134, hspec⟩ := hgen b b' h_mem_1387 h_loc_1700
  have commuting_matrix_polynomial_relation := hspec p q x y hp hq hxb hyb
  have : CharZero S.E := charZero_of_injective_algebraMap (algebraMap S.k S.E).injective
  have : CharZero K₂ := charZero_of_injective_algebraMap (algebraMap S.E K₂).injective
  set X₀ : Fin (S.r + 1) → K₂ := fun l => s * (i (ζ l) / i (ζ b))
  set Y₀ : Fin (S.r + 1) → K₂ := fun l => s' * (i' (ζ l) / i' (ζ b'))
  have ha₀ : aeval (Sum.elim X₀ Y₀) d₀ ≠ 0 := fun h0 => ha (by
    have := commuting_matrix_polynomial_relation (MvPolynomial.map (algebraMap S.k S.E) d₀) (by rw [aeval_map_algebraMap]; exact h0)
    rwa [aeval_map_algebraMap] at this)
  have h_ne_zero_205 : X₀ b ≠ 0 := by
    simp only [X₀, div_self ((map_ne_zero i).2 h_mem_1387), mul_one]
    exact hind.ne_zero (Sum.inl (Sum.inr ()))
  have h_ne_zero_1255 : Y₀ b' ≠ 0 := by
    simp only [Y₀, div_self ((map_ne_zero i').2 h_loc_1700), mul_one]
    exact hind.ne_zero (Sum.inr (Sum.inr ()))
  have hmem := exists_integral_coordinate S hθ (law_mem_presentation S) h_loc_25062 h_mem_134 (hΛ b) (hΛ b') h_ne_zero_205 h_ne_zero_1255 ha₀
  set integer_constraint_entry : (T₀ ⊕ Unit) ⊕ (T₀ ⊕ Unit) → K₂ :=
    Sum.elim (Sum.elim (fun t : T₀ => i (ζ t)) fun _ => s) (Sum.elim (fun t : T₀ => i' (ζ t)) fun _ => s')
  let NaturalMatrixEmbedding := indexed_field_of_algebraic_independent integer_constraint_entry (hind.restrictScalars (algebraMap ℚ S.E).injective)
  have hA := hT.1.alg_size_arithmetic
  have h4 : ∀ c, 4 ≤ G c := fun c => by have := twice_succ_le_prime_power_window hG c; omega
  have h_le_7478 : g ≤ G g := (polynomial_growth_condition_4.lt_prime_power_window hG g).le
  have hθs : Alg_102 g NaturalMatrixEmbedding.y (algebraMap S.k K₂ θ) := alg_of_size_of_bounded_root _ hμ0 h_loc_15469 h_loc_16723
  have h_loc_18213 : ∀ (f : K₀ →ₐ[S.E] K₂) (j : T₀ → (T₀ ⊕ Unit) ⊕ (T₀ ⊕ Unit)), Function.Injective j →
      (∀ t, integer_constraint_entry (j t) = f (ζ t)) → ∀ (c : K₂), Alg_102 2 NaturalMatrixEmbedding.y c →
      ∀ o, ∀ l, Alg_102 (G^[4] g) NaturalMatrixEmbedding.y (c * (f (ζ l) / f (ζ o))) := by
    intro f j hj h_loc_10244 c hc o l
    have hz : ∀ m, Alg_102 g NaturalMatrixEmbedding.y (f (ζ m)) := fun m =>
      alg_108 (f : K₀ →+* K₂) (w := fun t : T₀ => ζ t) j hj h_loc_10244 (int_109.2.2.2 m)
    have hinv := Pol_100.integral_subfield_condition_1.exi_104 hA (hz o)
    have h1 := (hA NaturalMatrixEmbedding (G g) _ _ ((hz l).mono h_le_7478) hinv).2.1
    have h2 := (hA NaturalMatrixEmbedding (G (G g)) _ _ (hc.mono ((h4 _).trans' (by omega))) h1).2.1
    rw [div_eq_mul_inv]
    refine h2.mono ?_
    exact iterate_mono_of_prime_power_window hG g (i := 3) (j := 4) (by omega)
  have hXs : ∀ l, Alg_102 (G^[4] g) NaturalMatrixEmbedding.y (X₀ l) :=
    h_loc_18213 i (fun t => Sum.inl (Sum.inl t)) (fun _ _ h => by simpa using h) (fun _ => rfl) s
      (weight_size_bound integer_constraint_entry (Sum.inl (Sum.inr ()))) b
  have h_mem_1290 : ∀ l, Alg_102 (G^[4] g) NaturalMatrixEmbedding.y (Y₀ l) :=
    h_loc_18213 i' (fun t => Sum.inr (Sum.inl t)) (fun _ _ h => by simpa using h) (fun _ => rfl) s'
      (weight_size_bound integer_constraint_entry (Sum.inr (Sum.inr ()))) b'
  have hT₀ : T₀.card ≤ S.r + 1 := (Finset.card_le_univ T₀).trans (by simp)
  have hτ : Fintype.card NaturalMatrixEmbedding.τ ≤ G g := by
    have := twice_succ_le_prime_power_window hG g
    simp only [NaturalMatrixEmbedding, indexed_field_of_algebraic_independent, Fintype.card_sum, Fintype.card_coe, Fintype.card_unit]
    omega
  obtain ⟨map_product_le_add_degree_1, h_loc_16552⟩ := projective_coordinate_size_bound_1 hT.1 hG S hL hr NaturalMatrixEmbedding hτ hθs hXs h_mem_1290 b b' hd₀
  have h_le_6636 : G g ≤ G (G^[8] g) := hG.1 ((polynomial_growth_condition_4.add_le_iterate_succ_of_le_iterate_2 hG g 8).trans' (by omega))
  obtain ⟨P, hP⟩ := exists_integral_polynomial_relation hT.1 map_product_le_add_degree_1 (fun l => (weight_size_bound integer_constraint_entry l).mono ((h4 _).trans' (by omega)))
    (hτ.trans h_le_6636) h_loc_16552 ha₀ hmem
  exact ⟨P, specialization_of_nonvanishing_product S θ (homogeneous_relations S) b b' d₀ commuting_matrix_polynomial_relation (mul_ne_zero (mul_ne_zero hxb hyb) ha) _ P hP⟩

theorem map_coeff_aeval_option {σ k E : Type} [Field k] [Field E] [Algebra k E] (O : ValuationSubring E) {θ : k}
    (hθ : algebraMap k E θ ∈ O) (q : MvPolynomial (Option σ) ℤ) (α : σ →₀ ℕ) :
    algebraMap k E ((aeval (fun o : Option σ => o.elim (C θ) X) q).coeff α) ∈ O := by
  classical
  induction q using MvPolynomial.induction_on generalizing α with
  | C a =>
    rw [aeval_C, MvPolynomial.algebraMap_apply, coeff_C]
    split_ifs
    · simp [intCast_mem]
    · rw [map_zero]; exact O.zero_mem
  | add p q hp hq => simpa [map_add] using add_mem (hp α) (hq α)
  | mul_X p o hp =>
    rcases o with _ | s
    · rw [map_mul, aeval_X, Option.elim_none, mul_comm, coeff_C_mul, map_mul]
      exact mul_mem hθ (hp α)
    · rw [map_mul, aeval_X, Option.elim_some, coeff_mul_X']
      split_ifs
      · exact hp _
      · rw [map_zero]; exact O.zero_mem

theorem exists_primitive_polynomial_presentation {S : SmoothHomogeneousPresentation} (hΛ : ∀ b, S.ω.Λ b = ∅) (O : ValuationSubring S.E) (p : S.G.FieldValuedPoint S.E) :
    ∃ x, p.BaseChangeCompatibility x ∧ S.valuation_ring_coordinates O x := by
  obtain ⟨m, -, hm⟩ := Finset.exists_max_image Finset.univ (fun l => O.valuation (p.1.rep l)) Finset.univ_nonempty
  have eva_108 : p.1.rep m ≠ 0 := by
    intro h0
    apply (HomogeneousCoefficientSystem.FieldValuedPoint.base_change_compatible_rep p).local_factor_congruence
    funext l
    have := hm l (Finset.mem_univ l)
    rw [h0, map_zero] at this
    exact (map_eq_zero O.valuation).1 (le_antisymm this zero_le)
  refine ⟨(p.1.rep m)⁻¹ • p.1.rep, (HomogeneousCoefficientSystem.FieldValuedPoint.base_change_compatible_rep p).smul (inv_ne_zero eva_108), fun l => ?_, m, hΛ m, ?_⟩
  · rw [Pi.smul_apply, smul_eq_mul, ← O.valuation_le_one_iff, map_mul, map_inv₀, mul_comm]
    have h1 : O.valuation (p.1.rep m) ≠ 0 := (map_ne_zero _).2 eva_108
    calc O.valuation (p.1.rep l) * (O.valuation (p.1.rep m))⁻¹
        ≤ O.valuation (p.1.rep m) * (O.valuation (p.1.rep m))⁻¹ := mul_le_mul_left (hm l (Finset.mem_univ l)) _
      _ = 1 := mul_inv_cancel₀ h1
  · rw [Pi.smul_apply, smul_eq_mul, inv_mul_cancel₀ eva_108, map_one]

end number_field_finite_place_condition

open number_field_finite_place_condition in
theorem finite_place_criterion : number_field_finite_place_condition := by
  intro G G' blo_104 hT S g θ hA
  classical
  have hG := blo_104.1
  have : CharZero S.E := charZero_of_injective_algebraMap (algebraMap S.k S.E).injective
  have h_ne_zero_861 := hA
  obtain ⟨⟨_, hD, hL⟩, hΛ, -⟩ := h_ne_zero_861
  obtain ⟨-, ⟨μ, hμ0, h_loc_15469, h_loc_16723⟩, -⟩ := hD
  set R := (2 ^ G (G (G^[8] g))).factorial
  have hlo_118 : (R : S.E) ≠ 0 := Nat.cast_ne_zero.2 (Nat.factorial_ne_zero _)
  have h_loc_14013 : R ≤ G^[12] g := by
    calc R ≤ G (2 ^ G (G (G^[8] g))) := polynomial_growth_condition_4.factorial_mul_exp_pow_le hG _
      _ ≤ G (G (G (G (G^[8] g)))) := hG.1 (polynomial_growth_condition_4.two_pow_succ_le_of_scale_separation hG _)
      _ = G^[12] g := by simp only [apply_iterate_eq_succ (G := G)]
  have h12 : G^[12] g + 2 ≤ G' g := by
    have key : G^[2] (G^[12] g) ≤ G' g := by
      rw [← Function.iterate_add_apply]
      exact polynomial_growth_condition_4.iterate_le_majorant blo_104 g (by norm_num)
    change G (G (G^[12] g)) ≤ G' g at key
    have a1 := polynomial_growth_condition_4.lt_prime_power_window hG (G^[12] g)
    have a2 := polynomial_growth_condition_4.lt_prime_power_window hG (G (G^[12] g))
    omega
  have h_le_7143 : g ≤ G' g := (polynomial_growth_condition_4.add_le_iterate_succ_of_le_iterate_2 hG g 12).trans' (by omega) |>.trans (by omega)
  refine ⟨{algebraMap S.k S.E θ, (R : S.E)⁻¹}, ⟨(Finset.card_le_two).trans (by omega), fun t ht => ?_⟩,
    fun O hO => ?_⟩
  · rcases Finset.mem_insert.1 ht with rfl | ht
    · exact ⟨μ, hμ0, h_loc_15469.mono h_le_7143, (map_polynomial_substitution (algebraMap S.k S.E) (fun _ => θ) μ).symm.trans
        (by rw [h_loc_16723, map_zero])⟩
    · rw [Finset.mem_singleton.1 ht]
      refine ⟨C (R : ℤ) * X () - 1, fun h0 => ?_, ?_, ?_⟩
      · have := congrArg (MvPolynomial.eval fun _ : Unit => (0 : ℤ)) h0
        simp at this
      · have h1 : Bounded_1 (G^[12] g) (C (R : ℤ) : MvPolynomial Unit ℤ) := bounded_int_const _ (by
          have := Nat.lt_two_pow_self (n := G^[12] g)
          simp only [Int.natAbs_natCast]
          omega)
        exact (((h1.mul (degree_coeff_bound_variable ())).fg_adjoin_and_is_transcendence_basis (bounded_of_variable_or_constant _))).mono (by omega)
      · simp [hlo_118]
  have h_mem_1882 : algebraMap S.k S.E θ ∈ O := hO _ (Finset.mem_insert_self _ _)
  have h_loc_7541 : (R : S.E)⁻¹ ∈ O := hO _ (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
  have h_loc_16840 : O.valuation (R : S.E) = 1 := by
    have h1 := (O.valuation_le_one_iff _).2 h_loc_7541
    have h2 : O.valuation (R : S.E) ≤ 1 := (O.valuation_le_one_iff _).2 (natCast_mem O R)
    have h3 := congrArg O.valuation (mul_inv_cancel₀ hlo_118)
    rw [map_mul, map_one] at h3
    refine le_antisymm h2 ?_
    by_contra h4
    exact absurd h3 (ne_of_lt ((mul_le_of_le_one_right' h1).trans_lt (not_le.1 h4)))
  have hcoeff : ∀ j l, ∀ t ∈ (S.G.law j l).coeffs, algebraMap S.k S.E t ∈ O := by
    intro j l t ht
    obtain ⟨α, -, rfl⟩ := (MvPolynomial.mem_coeffs_iff).1 ht
    obtain ⟨q, -, e⟩ := hL j l
    rw [← e]
    exact map_coeff_aeval_option O h_mem_1882 q α
  have h_loc_3471 : ∀ (p q : S.G.FieldValuedPoint S.E) x y, p.BaseChangeCompatibility x → q.BaseChangeCompatibility y → S.valuation_ring_coordinates O x → S.valuation_ring_coordinates O y →
      ∃ j, S.valuation_ring_coordinates O fun l => aeval (Sum.elim x y) (S.G.law j l) := by
    intro p q x y hp hq hx hy
    obtain ⟨h_loc_13692, b, -, hxb⟩ := hx
    obtain ⟨h_mem_1530, b', -, hyb⟩ := hy
    have h_mem_2226 : ∀ s, Sum.elim x y s ∈ O := by rintro (s | s) <;> simp [h_loc_13692, h_mem_1530]
    have analytic_polynomial_condition_of_special_linear : x b ≠ 0 := fun h => by simp [h] at hxb
    have h_loc_513 : y b' ≠ 0 := fun h => by simp [h] at hyb
    obtain ⟨j₁, l₁, h₁⟩ := S.G.complete _ p q x y hp hq
    obtain ⟨⟨j, l⟩, -, hmax⟩ := Finset.exists_max_image Finset.univ
      (fun p : Fin S.G.n × Fin (S.r + 1) => O.valuation (aeval (Sum.elim x y) (S.G.law p.1 p.2)))
      ⟨(j₁, l₁), Finset.mem_univ _⟩
    set a := aeval (Sum.elim x y) (S.G.law j l)
    have ha : a ≠ 0 := by
      intro h0
      have h_loc_23187 : O.valuation a = 0 := by rw [h0, map_zero]
      have := hmax (j₁, l₁) (Finset.mem_univ _)
      rw [h_loc_23187] at this
      exact h₁ ((map_eq_zero O.valuation).1 (le_antisymm this zero_le))
    have h_mem_745 : ∀ j' l', aeval (Sum.elim x y) (S.G.law j' l') ∈ O := fun j' l' =>
      exists_valuation_subgroup.aeval_mem_of_integral_coeffs O _ (hcoeff j' l') h_mem_2226
    obtain ⟨P, hP⟩ := base_change_compatibility_pair hT hG hA hp hq analytic_polynomial_condition_of_special_linear h_loc_513 (law_mem_presentation S j l) ha
    have h_loc_13940 : ∀ t : S.E, O.valuation t = 1 → t⁻¹ ∈ O := fun t ht =>
      (O.valuation_le_one_iff _).1 (by rw [map_inv₀, ht, inv_one])
    have hav : O.valuation a ≠ 0 := (map_ne_zero _).2 ha
    have h_mem_2452 : ∀ i, exists_finite_bihomogeneous_relations S θ (homogeneous_relations S) x y b b' a i ∈ O := by
      rintro (_ | _ | s | (_ | _) | d)
      · exact h_mem_745 j l
      · exact h_mem_1882
      · exact h_mem_2226 s
      · exact h_loc_13940 _ hyb
      · exact h_loc_13940 _ hxb
      · obtain ⟨⟨j', l'⟩, -, hd⟩ := Finset.mem_image.1 d.2
        change aeval (Sum.elim x y) d.1 / a ∈ O
        rw [← hd, ← O.valuation_le_one_iff, map_div₀, div_le_one₀ (zero_lt_iff.2 hav)]
        exact hmax (j', l') (Finset.mem_univ _)
    have h_loc_11310 : ∀ Q : MvPolynomial (relation_family S (homogeneous_relations S)) ℤ, aeval (exists_finite_bihomogeneous_relations S θ (homogeneous_relations S) x y b b' a) Q ∈ O := by
      intro Q
      induction Q using MvPolynomial.induction_on with
      | C c => simp [intCast_mem]
      | add p q hp hq => rw [map_add]; exact add_mem hp hq
      | mul_X p i hp => rw [map_mul, aeval_X]; exact mul_mem hp (h_mem_2452 i)
    have h1 : O.valuation (aeval (exists_finite_bihomogeneous_relations S θ (homogeneous_relations S) x y b b' a) P) ≤ 1 := (O.valuation_le_one_iff _).2 (h_loc_11310 P)
    have h2 := congrArg O.valuation hP
    rw [map_mul, h_loc_16840] at h2
    have h3 : O.valuation a ≤ 1 := (O.valuation_le_one_iff _).2 (h_mem_745 j l)
    have wed_100 : O.valuation a = 1 := by
      refine le_antisymm h3 ?_
      by_contra h4
      exact absurd h2 (ne_of_lt ((mul_le_of_le_one_right' h1).trans_lt (not_le.1 h4))).symm
    exact ⟨j, fun l' => h_mem_745 j l', l, hΛ l, wed_100⟩
  refine ⟨fun j l α => ?_, ?_, h_loc_3471⟩
  · obtain ⟨q, -, e⟩ := hL j l
    rw [← e]
    exact map_coeff_aeval_option O h_mem_1882 q α
  · obtain ⟨x, hx, hxp⟩ := exists_primitive_polynomial_presentation hΛ O 0
    obtain ⟨j, hj⟩ := h_loc_3471 0 0 x x hx hx hxp hxp
    have h0 := witt_subtraction_valuation_condition.base_change_compatibility_sub hx hx hj
    rw [sub_self] at h0
    exact ⟨_, h0, hj⟩

end Corollaries_1.LogCotangent_1
