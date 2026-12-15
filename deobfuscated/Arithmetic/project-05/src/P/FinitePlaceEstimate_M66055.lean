module
public import P.IntegralSpecializationOfKerLe_M64251
public import P.AlgOfSizeMono_M54666
public import P.AlgOfSizeMono_M26419
public import P.BoundedRenameOfLe_M22431
public import P.AbsoluteValueExtensionEstimate_M65463

@[expose] public section

noncomputable section
namespace Corollaries_1.LogCotangent_1
open MvPolynomial w_arith.V.EffectiveForm_1 finite_place_bound_2

theorem finite_place_estimate_8 : finite_place_bound_2 := by
  intro G G' blo_104 hT hN _ g ι τ E Ω _ _ _ _ _ _ _ _ v w hcard wed_100 hw
  classical
  have : CharZero Ω := charZero_of_injective_algebraMap (algebraMap E Ω).injective
  have h_loc_2020 : Pol_100.EquivariantRadialContraction G := hT.1
  obtain ⟨-, h_loc_22492, -, -, -, h_arg_14177, -, -, -, -, hInt, -⟩ := hT.1
  have hG : Num_100 G := blo_104.1
  obtain ⟨evr_100, blm_100, def_100, par_102, auxiliary_height_bound, polynomial_matrix_data_1, ideal_polynomial_data, hlo_149, assemble_block_matrix, h_loc_24637, residue_bound, ad_mul_vec_eq_zero_2, index_matrix⟩ := absolute_value_extension_estimate blo_104 g
  have h_measurable_43 : ∀ {a b : ℕ}, a ≤ b → G a ≤ G b := fun h => hG.1 h
  have mono : ∀ {a b : ℕ} {x : Ω}, a ≤ b → Alg_102 a v x → Alg_102 b v x :=
    fun hab h => lifted_polynomial_growth.exceptional_mono_1 h hab
  have hι : Fintype.card ι ≤ g := by omega
  have hτ : Fintype.card τ ≤ g := by omega
  have h_loc_18550 : AlgebraicIndependent ℚ v := (algebraic_independent_iff_rat v).1 wed_100
  let B : FinitelyIndexedField := { K := Ω, τ := τ, y := v, indep := h_loc_18550 }
  let c : Empty → Ω := Empty.elim
  have h_le_366 : ∀ m, g ≤ m → B.Inv_100 m c := fun m hm => ⟨by simp only [B]; omega, by simp, fun l => l.elim⟩
  have h_le_579 : ∀ m, g ≤ m → B.Inv_100 m w := fun m hm => ⟨by simp only [B]; omega, by omega, fun l => mono hm (hw l)⟩
  obtain ⟨r, h_loc_1138, h_arg_5163, h_arg_9152, h_arg_12904⟩ := hN B g Empty ι c w (h_le_366 g le_rfl) (h_le_579 g le_rfl)
  set y : Fin r → Ω := fun k => ∑ i, (h_loc_1138 k i : Ω) * w i
  have hr : r ≤ G g := by simpa using h_arg_5163.2.1
  have h_loc_22216 : AlgebraicIndependent ℚ y := algebraic_independent_rat_of_empty h_arg_9152
  have h_loc_18099 : AlgebraicIndependent E y := (algebraic_independent_iff_rat y).2 h_loc_22216
  obtain ⟨ρ, hρ⟩ := exists_empty_gen_embedding E Ω
  have hlo_136 : ∀ k, ∃ a : ι → Ω, (∀ j, a j ∈ gen c ∧ Alg_102 (G (G g)) v (a j)) ∧ y k = ∑ j, a j * w j := by
    intro k
    refine h_arg_14177 B (G g) Empty ι c w (y k) (h_le_366 _ evr_100) (h_le_579 _ evr_100) (h_arg_5163.2.2 k) ?_
    have e : y k = ∑ i, ((h_loc_1138 k i : gen c)) • w i := by
      simp [y, Algebra.smul_def]
    rw [e]
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  choose a ha hya using hlo_136
  let ℓ : Fin r → ι → E := fun k j => ρ ⟨a k j, (ha k j).1⟩
  have hℓ : ∀ k, y k = ∑ i, algebraMap E Ω (ℓ k i) * w i := fun k => by
    rw [hya k]
    simp [ℓ, hρ]
  have h_loc_24701 : ∀ k i, Alg_102 (G (G g)) v (algebraMap E Ω (ℓ k i)) := fun k i => by
    simpa [ℓ, hρ] using (ha k i).2
  have h_loc_24161 : ∀ p : MvPolynomial (Fin r) (gen c), aeval (R := E) y (MvPolynomial.map ρ p) = aeval y p := by
    intro p
    rw [aeval_def, aeval_def, eval₂_map]
    congr 1
    exact RingHom.ext hρ
  have h_loc_5996 : ∀ (W : Polynomial (MvPolynomial (Fin r) (gen c))) (x : Ω),
      (W.map (MvPolynomial.map ρ)).eval₂ (aeval (R := E) y).toRingHom x = W.eval₂ (aeval y).toRingHom x := by
    intro W x
    rw [Polynomial.eval₂_map]
    congr 1
    exact RingHom.ext h_loc_24161
  have h_le_5658 : G g ≤ G (G g) := h_measurable_43 evr_100
  have h_loc_8067 : B.Inv_100 (G (G g)) y := ⟨by simp only [B]; omega, by simp; omega,
    fun k => mono (h_measurable_43 evr_100) (h_arg_5163.2.2 k)⟩
  have hint : ∀ i, ∃ W : Polynomial (MvPolynomial (Fin r) E), W.Monic ∧ W.natDegree ≤ polynomial_index_count G g ∧
      W.eval₂ (aeval y).toRingHom (w i) = 0 := by
    intro i
    obtain ⟨W, h_loc_23711, h_loc_999, -, h_ne_zero_699⟩ := hInt B (G (G g)) Empty (Fin r) c y (w i) (h_le_366 _ (evr_100.trans (h_measurable_43 evr_100)))
      h_loc_8067 (mono (evr_100.trans (h_measurable_43 evr_100)) (hw i)) (h_arg_12904 i)
    exact ⟨W.map (MvPolynomial.map ρ), h_loc_23711.map _, Polynomial.natDegree_map_le.trans h_loc_999,
      (h_loc_5996 W (w i)).trans h_ne_zero_699⟩
  let u : (ι → ℕ) → Ω := fun t => ∑ i, (t i : Ω) * w i
  have h_loc_6062 : ∀ t, IsIntegral (Algebra.adjoin (gen c) (Set.range y)) (u t) := fun t =>
    IsIntegral.sum _ fun i _ => by rw [← nsmul_eq_mul]; exact (h_arg_12904 i).nsmul _
  let : Algebra (MvPolynomial (Fin r) E) Ω := (aeval (R := E) y).toRingHom.toAlgebra
  have hinj : Function.Injective (algebraMap (MvPolynomial (Fin r) E) Ω) :=
    algebraicIndependent_iff_injective_aeval.1 h_loc_18099
  have : Module.IsTorsionFree (MvPolynomial (Fin r) E) Ω := Module.isTorsionFree_iff_algebraMap_injective.2 hinj
  have h_loc_6832 : ∀ t, IsIntegral (MvPolynomial (Fin r) E) (u t) := by
    intro t
    obtain ⟨p, hm, hp⟩ := h_loc_6062 t
    refine ⟨(p.map h_arg_9152.aevalEquiv.symm.toRingHom).map (MvPolynomial.map ρ), (hm.map _).map _, ?_⟩
    rw [show algebraMap (MvPolynomial (Fin r) E) Ω = (aeval (R := E) y).toRingHom from rfl, h_loc_5996,
      Polynomial.eval₂_map]
    convert hp
    ext s
    exact congrArg Subtype.val (h_arg_9152.aevalEquiv.apply_symm_apply s)
  let P : (ι → ℕ) → Polynomial (MvPolynomial (Fin r) E) := fun t => minpoly (MvPolynomial (Fin r) E) (u t)
  have hP : ∀ t, (P t).Monic ∧ (P t).eval₂ (aeval y).toRingHom (∑ i, (t i : Ω) * w i) = 0 ∧
      ∀ Q : Polynomial (MvPolynomial (Fin r) E), Q.eval₂ (aeval y).toRingHom (∑ i, (t i : Ω) * w i) = 0 →
        P t ∣ Q := fun t =>
    ⟨minpoly.monic (h_loc_6832 t), by
      have := minpoly.aeval (MvPolynomial (Fin r) E) (u t)
      rw [Polynomial.aeval_def] at this
      exact this,
      fun Q hQ => minpoly.isIntegrallyClosed_dvd (h_loc_6832 t) (by rw [Polynomial.aeval_def]; exact hQ)⟩
  have height_bound_scaled_monomial : ∀ t : ι → ℕ, (∀ i, t i ≤ max_101 G g) → (rational_shadow_estimate ℓ (P t) t).totalDegree ≤ 2 * degree_bound_of_growth G g ∧
      ∀ β, Exceptional_1 (coset_polynomial_size G g) fun _ : Unit => (rational_shadow_estimate ℓ (P t) t).coeff β := by
    intro t ht
    have thr_100 : max_101 G g + 1 + Fintype.card ι ≤ max_101 G g * g + polynomial_index_count G g := by
      have h1 : g < G g := by have := hG.2 g; nlinarith [Nat.lt_pow_self (show 1 < g + 2 by omega) (n := g + 2)]
      rcases Nat.eq_zero_or_pos g with h0 | h0
      · subst h0
        have : max_101 G 0 = 1 := by simp [max_101]
        have h2 : G 0 < G (G 0) := by have := hG.2 (G 0); nlinarith [Nat.lt_pow_self (show 1 < G 0 + 2 by omega) (n := G 0 + 2)]
        omega
      · have : max_101 G g ≤ max_101 G g * g := Nat.le_mul_of_pos_right _ h0
        omega
    have hb : Bounded_1 (max_101 G g + 1 + Fintype.card ι) (∑ i, C (t i : ℤ) * X i : MvPolynomial ι ℤ) := by
      have := number_field_absolute_value_comparison_1.bounded_sum_of_card_le_pow_two (g := max_101 G g + 1) Finset.univ (fun i => (C (t i : ℤ) * X i : MvPolynomial ι ℤ))
        fun i _ => number_field_absolute_value_comparison_1.mv_polynomial_mul_bounded_add (local_field_condition.bounded_int_const _ (by
          simpa using (ht i).trans (Nat.lt_two_pow_self).le)) (local_field_condition.degree_coeff_bound_variable i)
      simpa using this
    have hq : Quo_100 (max_101 G g * g + polynomial_index_count G g) w (u t) :=
      ⟨_, 1, local_field_condition.effective_form_bound_mono thr_100 hb, local_field_condition.bounded_int_const 1 (by simpa using Nat.one_le_two_pow), by simp, by simp [u]⟩
    have hu : Alg_102 (polynomial_complexity_bound_of_functions G g) v (u t) := (h_loc_22492 B _ ι).1 w (u t) (fun l => mono par_102 (hw l)) hq
    have h_loc_18892 : B.Inv_100 (polynomial_complexity_bound_of_functions G g) y := ⟨by simp only [B]; omega, by simp; omega,
      fun k => mono (by omega) (h_arg_5163.2.2 k)⟩
    obtain ⟨Q, h_monic_31, h_loc_7783, one_sub_commutes_ad, h_ne_zero_368⟩ := hInt B (polynomial_complexity_bound_of_functions G g) Empty (Fin r) c y (u t) (h_le_366 _ (by omega)) h_loc_18892 hu
      (h_loc_6062 t)
    obtain ⟨h_loc_13041, hPc, hPs⟩ := monic_factor_degree_bound_1 h_loc_2020 hG B (σ := Fin r) (m := genus_bound_of_growth G g) (P := P t)
      (Q := Q.map (MvPolynomial.map ρ)) (hP t).1 (h_monic_31.map _) ((hP t).2.2 _ (by rw [h_loc_5996]; exact h_ne_zero_368))
      (by simp only [B]; omega) (by simp; omega) (Polynomial.natDegree_map_le.trans h_loc_7783)
      (fun k => by rw [Polynomial.coeff_map]; exact (lifted_polynomial_growth.mv_polynomial_total_degree_map_le _ _).trans (one_sub_commutes_ad k).1)
      (fun k α => by rw [Polynomial.coeff_map, MvPolynomial.coeff_map, hρ]; exact (one_sub_commutes_ad k).2 α)
    obtain ⟨exists_weighted_homogeneous_monic_relation, log_height_le_of_size_bound⟩ := polynomial_family_coefficient_bound h_loc_22492 B ℓ (P t) t (m := degree_bound_of_growth G g) (by omega) (by omega)
      (fun i => (ht i).trans hlo_149) (by omega) (fun k => (hPc k).trans assemble_block_matrix) (fun k i => mono h_loc_24637 (h_loc_24701 k i)) hPs
    exact ⟨exists_weighted_homogeneous_monic_relation, fun β => exceptional_const_of_alg_size wed_100 (log_height_le_of_size_bound β)⟩
  have hD1 : 1 ≤ polynomial_index_count G g := def_100
  have h_le_4917 : polynomial_index_count G g ^ Fintype.card ι ≤ max_101 G g := Nat.pow_le_pow_right hD1 hι
  let box : Finset (ι → ℕ) := Fintype.piFinset fun _ => Finset.range (polynomial_index_count G g ^ Fintype.card ι + 1)
  have h_le_1486 : ∀ t ∈ box, ∀ i, t i ≤ max_101 G g := fun t ht i =>
    (Nat.lt_succ_iff.1 (Finset.mem_range.1 (Fintype.mem_piFinset.1 ht i))).trans h_le_4917
  let d := 2 * degree_bound_of_growth G g
  let exists_independent_monomials : Finset (ι → ℕ) := Fintype.piFinset fun _ => Finset.range (d + 1)
  let V : Finset E := insert 0 (box.biUnion fun t =>
    exists_independent_monomials.image fun e => (rational_shadow_estimate ℓ (P t) t).coeff (Finsupp.equivFunOnFinite.symm e))
  let s : Finset (MvPolynomial ι E) := box.image fun t => rational_shadow_estimate ℓ (P t) t
  have h_le_6531 : 1 ≤ G' g := by omega
  have h_le_4332 : box.card ≤ (max_101 G g + 1) ^ g := by
    simp only [box, Fintype.card_piFinset, Finset.card_range, Finset.prod_const, Finset.card_univ]
    exact (Nat.pow_le_pow_left (by omega) _).trans (Nat.pow_le_pow_right (by omega) hι)
  have h_le_580 : exists_independent_monomials.card ≤ (2 * degree_bound_of_growth G g + 1) ^ g := by
    simp only [exists_independent_monomials, d, Fintype.card_piFinset, Finset.card_range, Finset.prod_const, Finset.card_univ]
    exact Nat.pow_le_pow_right (by omega) hι
  have h_loc_4964 : 1 ≤ (2 * degree_bound_of_growth G g + 1) ^ g := Nat.one_le_pow _ _ (by omega)
  refine ⟨V, s, ⟨?_, ?_⟩, ?_, ?_, ?_⟩
  · refine (Finset.card_insert_le _ _).trans ?_
    refine le_trans (Nat.add_le_add_right (Finset.card_biUnion_le.trans (Finset.sum_le_sum fun t _ =>
      Finset.card_image_le)) 1) ?_
    rw [Finset.sum_const, smul_eq_mul]
    exact le_trans (Nat.add_le_add_right (Nat.mul_le_mul h_le_4332 h_le_580) 1) index_matrix
  · intro x hx
    rcases Finset.mem_insert.1 hx with rfl | hx
    · exact lifted_polynomial_growth.exceptional_mono_1 ⟨X (), X_ne_zero _, local_field_condition.degree_coeff_bound_variable (), by simp⟩ h_le_6531
    · obtain ⟨t, ht, hx⟩ := Finset.mem_biUnion.1 hx
      obtain ⟨e, -, rfl⟩ := Finset.mem_image.1 hx
      exact lifted_polynomial_growth.exceptional_mono_1 ((height_bound_scaled_monomial t (h_le_1486 t ht)).2 _) residue_bound
  · exact Finset.card_image_le.trans (h_le_4332.trans (le_trans (Nat.le_mul_of_pos_right _ h_loc_4964) (by omega)))
  · intro q hq
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.1 hq
    refine ⟨(height_bound_scaled_monomial t (h_le_1486 t ht)).1.trans ad_mul_vec_eq_zero_2, fun α => ?_⟩
    by_cases hα : α ∈ (rational_shadow_estimate ℓ (P t) t).support
    · refine Finset.mem_insert_of_mem (Finset.mem_biUnion.2 ⟨t, ht, Finset.mem_image.2 ⟨α, ?_, by simp⟩⟩)
      refine Fintype.mem_piFinset.2 fun i => Finset.mem_range.2 (Nat.lt_succ_of_le ?_)
      exact (Finsupp.le_degree i α).trans ((le_totalDegree hα).trans (height_bound_scaled_monomial t (h_le_1486 t ht)).1)
    · rw [notMem_support_iff.1 hα]
      exact Finset.mem_insert_self _ _
  · intro L _ _ x
    constructor
    · intro hx
      refine integral_linear_combination_bound hℓ hint P hP fun t ht => hx _ (Finset.mem_image_of_mem _ ?_)
      exact Fintype.mem_piFinset.2 fun i => Finset.mem_range.2 (Nat.lt_succ_of_le (ht i))
    · intro commuting_matrix_polynomial_relation q hq
      obtain ⟨t, -, rfl⟩ := Finset.mem_image.1 hq
      refine commuting_matrix_polynomial_relation _ ?_
      rw [linear_substitution_eval_1]
      have e : (fun k => ∑ i, algebraMap E Ω (ℓ k i) * w i) = y := funext fun k => (hℓ k).symm
      rw [e]
      exact (hP t).2.1

end Corollaries_1.LogCotangent_1
