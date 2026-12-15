module
public import P.TangentRelationOfEmptySupport_M88160
public import P.DetRowSumExpand_M96032
public import P.AbsIntCastLe_M94214
public import P.VariableDerivativeEvaluation_M51838
public import P.IndexedVectorFamily_M09178
public import P.Specialise_M96793
public import P.AevalSpecialise_M69208
import P.AdjoinEqTopOfConsecutiveOrders_M71365

@[expose] public section

noncomputable section
namespace Corollaries_1.GeneratedCotangent_1.ArithmeticExtensions_2
open NumberField MvPolynomial w_arith.V.EffectiveForm_1

private lemma nonarchimedean_sum_le_of_forall_le_2 {F α : Type} [Field F] {abv : AbsoluteValue F ℝ}
    (h : IsNonarchimedean abv) (s : Finset α) (f : α → F) {M : ℝ} (hM : 0 ≤ M)
    (hf : ∀ i ∈ s, abv (f i) ≤ M) : abv (∑ i ∈ s, f i) ≤ M := by
  rcases s.eq_empty_or_nonempty with rfl | hs
  · simpa using hM
  · exact (h.apply_sum_le_sup hs).trans (Finset.sup'_le hs _ hf)

private lemma exists_bounded_nonzero_translate {F : Type} [Field F] (abv : AbsoluteValue F ℝ) {q : F}
    (hq : abv q ≤ 1) :
    ∃ β : Bool, (bif β then 1 + q else q) ≠ 0 ∧ abv (bif β then 1 + q else q) ≤ 2 ∧
      (IsNonarchimedean abv → abv (bif β then 1 + q else q) = 1) := by
  by_cases h : abv q = 1
  · refine ⟨false, fun h0 => ?_, by norm_num [h], fun _ => h⟩
    simp only [Bool.cond_false] at h0
    simp [h0] at h
  · have hlt : abv q < 1 := hq.lt_of_ne h
    refine ⟨true, fun h0 => ?_, ?_, fun hna => ?_⟩
    · simp only [Bool.cond_true] at h0
      have tangent_size_one_of_height_axioms : q = -1 := by linear_combination h0
      simp [tangent_size_one_of_height_axioms] at h
    · simp only [Bool.cond_true]
      calc abv (1 + q) ≤ abv 1 + abv q := abv.add_le _ _
        _ ≤ 2 := by rw [map_one]; linarith
    · simp only [Bool.cond_true]
      refine le_antisymm ((hna 1 q).trans (by rw [map_one]; exact max_le le_rfl hq)) ?_
      refine le_of_not_gt fun hgt => ?_
      have h1 := hna (1 + q) (-q)
      rw [show 1 + q + -q = 1 by ring, map_one, map_neg_eq_map] at h1
      exact (max_lt hgt hlt).not_ge h1

private lemma augmented_ratio_coordinates_apply {ι F : Type} [Field F] (T : Finset ι) {r : ℕ} (x : ι → F)
    (z : Fin (r + 1) → F) (b l : Fin (r + 1)) (β : Bool) :
    augmented_ratio_coordinates T x z (auxiliary_variable_index T b l β) = bif β then 1 + z l / z b else z l / z b := by
  cases β <;> rfl

private lemma reindexed_ratio_coordinates_apply {ι F : Type} [DecidableEq ι] [Field F] (T : Finset ι) {r : ℕ}
    (v : T → ι → F) (definable_exists_of_reindexing : Fin (r + 1) → ι) (z : Fin (r + 1) → F) (s : T) (b l : Fin (r + 1))
    (β : Bool) :
    extended_evaluation_vector T v definable_exists_of_reindexing z s (auxiliary_variable_index T b l β) = (v s (definable_exists_of_reindexing l) - z l / z b * v s (definable_exists_of_reindexing b)) / z b := by
  cases β <;> rfl

theorem homogeneous_system_bound_of_empty_index {g : ℕ} {k : Type} [Field k] [NumberField k] {θ : k} {r : ℕ}
    {h_arg_4678 : Type} [Fintype h_arg_4678] {ρ : h_arg_4678 → MvPolynomial (Fin (r + 1)) k} {deg : h_arg_4678 → ℕ}
    (h_le_1549 : ∀ i, (ρ i).IsHomogeneous (deg i)) (ω : HomogeneousMatrixFamily ρ) (hD : effective_coset_condition_1 g θ ρ ω)
    {F : Type} [Field F] [Algebra k F] (z : Fin (r + 1) → F) (o : Fin (r + 1)) (h_ne_208 : z o = 1)
    {ι : Type} [DecidableEq ι] (T : Finset ι) (x : ι → F) (definable_exists_of_reindexing : Fin (r + 1) → ι)
    (v : T → ι → F) (h_loc_17048 : ∀ s, w_arith.AmpleCotangent_1.Tangent_1 ρ z (fun l => v s (definable_exists_of_reindexing l)))
    {n : ℕ} (ν : Fin n ≃ T) (I₀ : Fin n → Fin ω.g) (hI₀ : indexed_vector_family_1 ω z o v definable_exists_of_reindexing ν I₀ ≠ 0)
    (abv : AbsoluteValue F ℝ) :
    ∃ J : T → T ⊕ truncated_polynomial_index ι T r, coordinate_minor (augmented_ratio_coordinates T x z) (extended_evaluation_vector T v definable_exists_of_reindexing z) J ≠ 0 ∧
      (IsNonarchimedean abv → ∀ t, abv (augmented_ratio_coordinates T x z (J t)) = 1) ∧
      ∀ I : Fin n → Fin ω.g,
        abv (indexed_vector_family_1 ω z o v definable_exists_of_reindexing ν I) ≤
            ((r + 1) * 2 ^ (g + 1) * max 1 (abv (algebraMap k F θ)) ^ g) ^ n *
              abv (coordinate_minor (augmented_ratio_coordinates T x z) (extended_evaluation_vector T v definable_exists_of_reindexing z) J) ∧
          (IsNonarchimedean abv → abv (indexed_vector_family_1 ω z o v definable_exists_of_reindexing ν I) ≤
            max 1 (abv (algebraMap k F θ)) ^ (g * n) *
              abv (coordinate_minor (augmented_ratio_coordinates T x z) (extended_evaluation_vector T v definable_exists_of_reindexing z) J)) := by
  set R := max 1 (abv (algebraMap k F θ))
  have hR1 : 1 ≤ R := le_max_left _ _
  have hlo_118 : 0 ≤ R := zero_le_one.trans hR1
  obtain ⟨b, -, hb⟩ :=
    Finset.exists_max_image Finset.univ (fun l => abv (z l)) Finset.univ_nonempty
  have h_le_1426 : 1 ≤ abv (z b) := by simpa [h_ne_208] using hb o (Finset.mem_univ o)
  have hzb : z b ≠ 0 := abv.pos_iff.mp (one_pos.trans_le h_le_1426)
  have hq (l) : abv (z l / z b) ≤ 1 := by
    rw [map_div₀, div_le_one (one_pos.trans_le h_le_1426)]
    exact hb l (Finset.mem_univ l)
  choose β hβ using fun l => exists_bounded_nonzero_translate abv (hq l)
  obtain ⟨U, hU⟩ : ∃ U : Fin (r + 1) → T ⊕ truncated_polynomial_index ι T r, ∀ l, U l = auxiliary_variable_index T b l (β l) :=
    ⟨_, fun _ => rfl⟩
  have h_loc_5908 (l) : augmented_ratio_coordinates T x z (U l) = bif β l then 1 + z l / z b else z l / z b := by
    rw [hU, augmented_ratio_coordinates_apply]
  have hUne (l) : augmented_ratio_coordinates T x z (U l) ≠ 0 := by
    rw [h_loc_5908]
    exact (hβ l).1
  obtain ⟨frame, hframe⟩ : ∃ frame : (Fin n → Fin (r + 1)) → T → T ⊕ truncated_polynomial_index ι T r,
      ∀ J t, frame J t = U (J (ν.symm t)) := ⟨_, fun _ _ => rfl⟩
  obtain ⟨jac, h_loc_2086⟩ : ∃ jac : (Fin n → Fin (r + 1)) → F,
      ∀ J, jac J = coordinate_minor (augmented_ratio_coordinates T x z) (extended_evaluation_vector T v definable_exists_of_reindexing z) (frame J) :=
    ⟨_, fun _ => rfl⟩
  obtain ⟨coef, h_loc_16179⟩ : ∃ coef : Fin ω.g → Fin (r + 1) → F,
      ∀ a l, coef a l = aeval (fun j => z j / z b) (ω.c a b l) * augmented_ratio_coordinates T x z (U l) :=
    ⟨_, fun _ _ => rfl⟩
  have h_loc_19942 (I) : indexed_vector_family_1 ω z o v definable_exists_of_reindexing ν I =
      ∑ J : Fin n → Fin (r + 1), (∏ i, coef (I i) (J i)) * jac J := by
    obtain ⟨derivation_eval_quotient, h_loc_23701⟩ : ∃ derivation_eval_quotient : Fin (r + 1) → Fin n → F,
        ∀ l s, derivation_eval_quotient l s = extended_evaluation_vector T v definable_exists_of_reindexing z (ν s) (U l) / augmented_ratio_coordinates T x z (U l) :=
      ⟨_, fun _ _ => rfl⟩
    have hentry : (Matrix.of fun i s => ∑ l, aeval z (ω.c (I i) o l) * v (ν s) (definable_exists_of_reindexing l)) =
        Matrix.of fun i s => ∑ l, coef (I i) l * derivation_eval_quotient l s := by
      ext i s
      simp only [Matrix.of_apply]
      rw [tangent_relation_of_empty_support h_le_1549 ω z o b h_ne_208 hzb (fun l => v (ν s) (definable_exists_of_reindexing l)) (h_loc_17048 (ν s)) (I i)]
      refine Finset.sum_congr rfl fun l _ => ?_
      have eva_108 := hUne l
      rw [h_loc_16179, h_loc_23701, hU l, reindexed_ratio_coordinates_apply, ← hU l]
      field_simp
    unfold indexed_vector_family_1
    rw [hentry, det_row_sum_expand]
    refine Finset.sum_congr rfl fun J _ => ?_
    congr 1
    rw [h_loc_2086, coordinate_minor, ← Matrix.det_submatrix_equiv_self ν.symm, ← Matrix.det_transpose]
    congr 1
    ext s t
    simp [h_loc_23701, hframe]
  have h_loc_11140 (a l) : abv (aeval (fun j => z j / z b) (ω.c a b l)) ≤ 2 ^ g * R ^ g ∧
      (IsNonarchimedean abv → abv (aeval (fun j => z j / z b) (ω.c a b l)) ≤ R ^ g) := by
    obtain ⟨p, hp, commuting_matrix_polynomial_relation⟩ := hD.exists_bounded_coeff_lift a b l
    have hy (i : Option (Fin (r + 1))) :
        abv ((fun w : Option (Fin (r + 1)) => w.elim (algebraMap k F θ) (fun j => z j / z b)) i) ≤
          R := by
      rcases i with _ | j
      · exact le_max_right _ _
      · exact (hq j).trans hR1
    have he : aeval (fun j => z j / z b) (ω.c a b l) =
        aeval (fun w : Option (Fin (r + 1)) => w.elim (algebraMap k F θ) (fun j => z j / z b))
          p := by
      rw [← commuting_matrix_polynomial_relation, aeval_specialize_none θ p
        (fun w : Option (Fin (r + 1)) => w.elim (algebraMap k F θ) (fun j => z j / z b)) rfl]
      rfl
    rw [he]
    exact ⟨valuation_aeval_bound_2 abv hp _ hR1 hy,
      fun hna => aeval_le_pow_of_bounded abv hna hp _ hR1 hy⟩
  have h_loc_16611 (a l) : abv (coef a l) ≤ 2 ^ (g + 1) * R ^ g ∧
      (IsNonarchimedean abv → abv (coef a l) ≤ R ^ g) := by
    have hu := hβ l
    rw [← h_loc_5908] at hu
    rw [h_loc_16179, map_mul]
    refine ⟨?_, fun hna => ?_⟩
    · calc _ ≤ 2 ^ g * R ^ g * 2 :=
            mul_le_mul (h_loc_11140 a l).1 hu.2.1 (abv.nonneg _) (by positivity)
        _ = _ := by ring
    · rw [hu.2.2 hna, mul_one]
      exact (h_loc_11140 a l).2 hna
  obtain ⟨h_arg_4351, -, h_loc_8806⟩ :=
    Finset.exists_max_image Finset.univ (fun J => abv (jac J)) Finset.univ_nonempty
  have hbound (I : Fin n → Fin ω.g) :
      abv (indexed_vector_family_1 ω z o v definable_exists_of_reindexing ν I) ≤ ((r + 1) * 2 ^ (g + 1) * R ^ g) ^ n * abv (jac h_arg_4351) ∧
        (IsNonarchimedean abv →
          abv (indexed_vector_family_1 ω z o v definable_exists_of_reindexing ν I) ≤ R ^ (g * n) * abv (jac h_arg_4351)) := by
    rw [h_loc_19942]
    refine ⟨?_, fun hna => ?_⟩
    · calc _ ≤ ∑ J : Fin n → Fin (r + 1), abv ((∏ i, coef (I i) (J i)) * jac J) :=
            abv.sum_le _ _
        _ ≤ ∑ _J : Fin n → Fin (r + 1), (2 ^ (g + 1) * R ^ g) ^ n * abv (jac h_arg_4351) := by
          refine Finset.sum_le_sum fun J _ => ?_
          rw [map_mul, map_prod]
          refine mul_le_mul ?_ (h_loc_8806 J (Finset.mem_univ J)) (abv.nonneg _) (by positivity)
          calc _ ≤ ∏ _i : Fin n, 2 ^ (g + 1) * R ^ g :=
                Finset.prod_le_prod₀ (fun _ _ => abv.nonneg _) (fun _ _ => (h_loc_16611 _ _).1)
            _ = _ := by simp
        _ = ((r + 1 : ℕ) : ℝ) ^ n * (2 ^ (g + 1) * R ^ g) ^ n * abv (jac h_arg_4351) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
            Fintype.card_fin, nsmul_eq_mul, Nat.cast_pow, mul_assoc]
        _ = _ := by
          rw [← mul_pow]
          congr 2
          push_cast
          ring
    · refine nonarchimedean_sum_le_of_forall_le_2 hna _ _ (by positivity) fun J _ => ?_
      rw [map_mul, map_prod, pow_mul]
      refine mul_le_mul ?_ (h_loc_8806 J (Finset.mem_univ J)) (abv.nonneg _) (by positivity)
      calc _ ≤ ∏ _i : Fin n, R ^ g :=
            Finset.prod_le_prod₀ (fun _ _ => abv.nonneg _) (fun _ _ => (h_loc_16611 _ _).2 hna)
        _ = _ := by simp
  refine ⟨frame h_arg_4351, fun h0 => ?_, fun hna t => ?_, fun I => ?_⟩
  · have h1 := (hbound I₀).1
    rw [h_loc_2086, h0, map_zero, mul_zero] at h1
    exact hI₀ (abv.eq_zero.mp (le_antisymm h1 (abv.nonneg _)))
  · rw [hframe, h_loc_5908]
    exact (hβ _).2.2 hna
  · rw [← h_loc_2086]
    exact hbound I

end Corollaries_1.GeneratedCotangent_1.ArithmeticExtensions_2
