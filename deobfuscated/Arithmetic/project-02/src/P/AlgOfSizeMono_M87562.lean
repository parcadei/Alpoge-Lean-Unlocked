module
public import P.ExistsIndependentSubfamilySpanEq_M24853
public import P.EffectiveFormBoundMono_M94007
public import P.Jump_M35996

@[expose] public section

noncomputable section
namespace Corollaries_1.LogCotangent_1.growth_duality_lift
open Module MvPolynomial w_arith.V.EffectiveForm_1 number_field_extension_of_intermediate number_field_valuation_condition_17.PolynomialHomomorphism

variable {G : ℕ → ℕ} {g : ℕ} {γ k : Type} [Fintype γ] [Field k] [CharZero k] {c : γ → k} {r : ℕ} {ι : Type}
  {ρ : ι → MvPolynomial (Fin (r + 1)) k} {ω : HomogeneousCoefficientSystem ρ} {K : Type} [Field K] [CharZero K] [Algebra k K]
  {o : Fin (r + 1)} {ξ : Fin (r + 1) → K} {Φ : ω.GeneratingPointData o ξ} {U : Finset γ} {T : Finset (Fin (r + 1))}

private theorem polynomial_bounded_mono_2 {σ : Type} {m m' : ℕ} {P : MvPolynomial σ ℤ} (hP : Bounded_1 m P) (h : m ≤ m') :
    Bounded_1 m' P :=
  (bombieri_lang_height_conjecture_holds_1 σ σ m m' P 0).1 h hP

private theorem alg_111 {τ L : Type} [CommRing L] {y : τ → L} {x : L} {m m' : ℕ} (h : m ≤ m')
    (hx : Alg_102 m y x) : Alg_102 m' y x := by
  obtain ⟨H, h0, hb, he⟩ := hx
  exact ⟨H, h0, polynomial_bounded_mono_2 hb h, he⟩

private theorem zero_alg_of_size {τ L : Type} [CommRing L] (y : τ → L) {m : ℕ} (hm : 1 ≤ m) : Alg_102 m y 0 :=
  ⟨X none, X_ne_zero _, polynomial_bounded_mono_2 ((bombieri_lang_height_conjecture_holds_1 (Option τ) τ 1 1 0 0).2.2.1 none) hm, by simp⟩

private theorem chart_card_sum_le_genus (hΦ : Φ.homogeneous_chart_data g c U T) : Fintype.card (U ⊕ T) ≤ g := by
  have h := hΦ.2.1
  have hU : U.card ≤ Fintype.card γ := Finset.card_le_univ U
  have hT : T.card ≤ r + 1 := (Finset.card_le_univ T).trans (Fintype.card_fin _).le
  rw [Fintype.card_sum, Fintype.card_coe, Fintype.card_coe]
  omega

private theorem scale_error_le_fourth_pow (hΦ : Φ.homogeneous_chart_data g c U T) : Φ.n ≤ g := by
  obtain ⟨a, ha⟩ := hΦ.2.2.2.1
  have hinj : Function.Injective a := by
    intro i j hij
    have h := ha i j
    rw [← hij, ha i i, if_pos rfl] at h
    by_contra eva_108
    rw [if_neg eva_108] at h
    exact one_ne_zero h
  have h := Fintype.card_le_of_injective a hinj
  rw [Fintype.card_fin, Fintype.card_fin] at h
  have := hΦ.2.1
  omega

private theorem combined_coordinate_derivative_size (hΦ : Φ.homogeneous_chart_data g c U T) (i : Fin Φ.n) {m : ℕ} (hm : g ≤ m) (t : U ⊕ T) :
    Alg_102 m (combine_selected_coordinates c U ξ T) (Φ.D i (combine_selected_coordinates c U ξ T t)) := by
  cases t with
  | inl j =>
    have h : Φ.D i (combine_selected_coordinates c U ξ T (Sum.inl j)) = 0 := Derivation.map_algebraMap _ _
    rw [h]
    exact zero_alg_of_size _ (by have := hΦ.2.1; omega)
  | inr t => exact alg_111 hm ((hΦ.2.2.2.2.2.2 t).2 i)

private theorem quotient_size_coordinate_ratio {b : Fin (r + 1)} (hb : ξ b ≠ 0) (β : Fin (r + 1) → Bool) (l : Fin (r + 1))
    {m : ℕ} (hm : 2 ≤ m) : Quo_100 m ξ (ξ l / ξ b) ∧ Quo_100 m ξ (thr_101 ξ b β l) := by
  have hX : ∀ i, Bounded_1 m (X i : MvPolynomial (Fin (r + 1)) ℤ) := fun i =>
    polynomial_bounded_mono_2 ((bombieri_lang_height_conjecture_holds_1 (Fin (r + 1)) (Fin (r + 1)) 1 1 0 0).2.2.1 i) (by omega)
  have h_loc_12064 : Bounded_1 m (X b + X l : MvPolynomial (Fin (r + 1)) ℤ) :=
    polynomial_bounded_mono_2 ((bombieri_lang_height_conjecture_holds_1 (Fin (r + 1)) (Fin (r + 1)) 1 1 (X b) (X l)).2.2.2.2.2.1
      ((bombieri_lang_height_conjecture_holds_1 (Fin (r + 1)) (Fin (r + 1)) 1 1 0 0).2.2.1 b)
      ((bombieri_lang_height_conjecture_holds_1 (Fin (r + 1)) (Fin (r + 1)) 1 1 0 0).2.2.1 l)) hm
  have hq : Quo_100 m ξ (ξ l / ξ b) :=
    ⟨X l, X b, hX l, hX b, by simpa using hb, by rw [aeval_X, aeval_X]; field_simp⟩
  refine ⟨hq, ?_⟩
  unfold thr_101
  cases h : β l with
  | false => exact hq
  | true =>
    refine ⟨X b + X l, X b, h_loc_12064, hX b, by simpa using hb, ?_⟩
    simp only [map_add, aeval_X, cond_true]
    field_simp

private theorem period_series_relation (hG : Num_100 G) (g : ℕ) : (2 ^ (g + 1) + 1) ^ (g + 1) ^ (g + 1) * g * g ≤ G^[3] g := by
  set A := (g + 2) ^ (g + 2) with h_arg_14139
  have hA : A ≤ G g := hG.2 g
  have hA1 : 0 < A := Nat.pow_pos (by omega)
  have h1 : 2 ^ (g + 1) + 1 ≤ A := by
    have h4 : 2 ^ (g + 2) ≤ A := Nat.pow_le_pow_left (by omega) _
    have h5 := Nat.one_le_two_pow (n := g + 1)
    rw [pow_succ 2 (g + 1)] at h4
    omega
  have h2 : (g + 1) ^ (g + 1) ≤ A :=
    (Nat.pow_le_pow_left (by omega) _).trans (Nat.pow_le_pow_right (by omega) (by omega))
  have h3 : g * g ≤ A := by
    have abv_100 : g * g ≤ (g + 2) ^ 2 := by nlinarith
    exact abv_100.trans (Nat.pow_le_pow_right (by omega) (by omega))
  calc (2 ^ (g + 1) + 1) ^ (g + 1) ^ (g + 1) * g * g
        = (2 ^ (g + 1) + 1) ^ (g + 1) ^ (g + 1) * (g * g) := by ring
    _ ≤ A ^ A * A := Nat.mul_le_mul ((Nat.pow_le_pow_left h1 _).trans (Nat.pow_le_pow_right hA1 h2)) h3
    _ = A ^ (A + 1) := by ring
    _ ≤ (A + 2) ^ (A + 2) := (Nat.pow_le_pow_left (by omega) _).trans (Nat.pow_le_pow_right (by omega) (by omega))
    _ ≤ G A := hG.2 A
    _ ≤ G (G g) := hG.1 hA
    _ ≤ G^[3] g := hG.iterate_le_size_add_mul (i := 2) (j := 3) (by norm_num) le_rfl

private def specialize_option_polynomial_1 {σ : Type} (v : σ → K) (H : MvPolynomial (Option σ) ℤ) : Polynomial K :=
  (optionEquivLeft ℤ σ H).map (aeval v).toRingHom

private theorem eval_option_specialization_3 {σ : Type} (v : σ → K) (H : MvPolynomial (Option σ) ℤ) (x : K) :
    (specialize_option_polynomial_1 v H).eval x = aeval (fun o : Option σ => o.elim x v) H := by
  unfold specialize_option_polynomial_1
  rw [Polynomial.eval_map]
  induction H using MvPolynomial.induction_on with
  | C a =>
    simp only [map_intCast, aeval_C, algebraMap_int_eq, eq_intCast]
    exact map_intCast (Polynomial.eval₂RingHom _ x) a
  | add p q hp hq => rw [map_add, Polynomial.eval₂_add, hp, hq, map_add]
  | mul_X p o hp =>
    rw [map_mul, Polynomial.eval₂_mul, hp, map_mul]
    cases o with
    | none => simp [optionEquivLeft_X_none]
    | some s => simp [optionEquivLeft_X_some]

private theorem option_specialization_ne_zero {σ : Type} {v : σ → K} (wed_100 : AlgebraicIndependent ℚ v)
    {H : MvPolynomial (Option σ) ℤ} (hH : H ≠ 0) : specialize_option_polynomial_1 v H ≠ 0 := by
  have hinj : Function.Injective (aeval v : MvPolynomial σ ℤ →ₐ[ℤ] K).toRingHom := by
    rw [injective_iff_map_eq_zero]
    intro p hp
    change aeval v p = 0 at hp
    rw [← aeval_map_algebraMap ℚ] at hp
    exact map_injective _ (algebraMap ℤ ℚ).injective_int (by rw [wed_100.eq_zero_of_aeval_eq_zero _ hp, map_zero])
  unfold specialize_option_polynomial_1
  rw [Ne, Polynomial.map_eq_zero_iff hinj]
  exact fun h => hH ((optionEquivLeft ℤ σ).injective (by rw [h, map_zero]))

private theorem option_specialization_nat_degree_le {σ : Type} (v : σ → K) {H : MvPolynomial (Option σ) ℤ} {e : ℕ}
    (hH : Bounded_1 e H) : (specialize_option_polynomial_1 v H).natDegree ≤ e :=
  Polynomial.natDegree_map_le.trans
    ((bombieri_lang_height_conjecture_holds_1 σ σ e e 0 0).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 H hH).1

abbrev WeightedSequenceRelations (g : ℕ) (Φ : ω.GeneratingPointData o ξ) (c : γ → k) (U : Finset γ) (T : Finset (Fin (r + 1))) : Type :=
  {β : K × Fin Φ.n // Alg_102 g (combine_selected_coordinates c U ξ T) β.1 ∧ Φ.D β.2 β.1 ≠ 0}

theorem weighted_sequence_cardinality_bound (hG : Num_100 G) (hΦ : Φ.homogeneous_chart_data g c U T) :
    Finite (WeightedSequenceRelations g Φ c U T) ∧ Nat.card (WeightedSequenceRelations g Φ c U T) ≤ G^[3] g := by
  classical
  let S := (auxiliary_polynomial_family_1 (Option (U ⊕ T)) g).filter fun H => H ≠ 0 ∧ Bounded_1 g H
  let F : Finset K := S.biUnion fun H => (specialize_option_polynomial_1 (combine_selected_coordinates c U ξ T) H).roots.toFinset
  have hmem : ∀ β : WeightedSequenceRelations g Φ c U T, β.1.1 ∈ F := by
    intro β
    obtain ⟨H, h_ne_zero_173, h_loc_24104, h_mem_1351⟩ := β.2.1
    refine Finset.mem_biUnion.2 ⟨H, Finset.mem_filter.2 ⟨mem_polynomial_finset_of_bounded h_loc_24104, h_ne_zero_173, h_loc_24104⟩, ?_⟩
    rw [Multiset.mem_toFinset, Polynomial.mem_roots (option_specialization_ne_zero hΦ.2.2.2.2.1 h_ne_zero_173), Polynomial.IsRoot,
      eval_option_specialization_3]
    exact h_mem_1351
  let f : WeightedSequenceRelations g Φ c U T → F × Fin Φ.n := fun β => (⟨β.1.1, hmem β⟩, β.1.2)
  have hf : Function.Injective f := by
    intro β β' h
    simp only [f, Prod.mk.injEq, Subtype.mk.injEq] at h
    exact Subtype.ext (Prod.ext h.1 h.2)
  refine ⟨Finite.of_injective f hf, ?_⟩
  have hcard : Nat.card (WeightedSequenceRelations g Φ c U T) ≤ F.card * Φ.n := by
    refine (Nat.card_le_card_of_injective f hf).trans_eq ?_
    rw [Nat.card_prod, Nat.card_eq_fintype_card, Nat.card_eq_fintype_card, Fintype.card_coe, Fintype.card_fin]
  have hF : F.card ≤ S.card * g := by
    refine Finset.card_biUnion_le.trans ((Finset.sum_le_sum fun H hH => ?_).trans_eq
      (by rw [Finset.sum_const, smul_eq_mul]))
    exact (Multiset.toFinset_card_le _).trans ((Polynomial.card_roots' _).trans
      (option_specialization_nat_degree_le _ (Finset.mem_filter.1 hH).2.2))
  have hσ : Fintype.card (Option (U ⊕ T)) ≤ g + 1 := by
    rw [Fintype.card_option]
    have := chart_card_sum_le_genus hΦ
    omega
  have hS : S.card ≤ (2 ^ (g + 1) + 1) ^ (g + 1) ^ (g + 1) :=
    (Finset.card_filter_le _ _).trans (card_auxiliary_polynomial_family_le.trans
      (Nat.pow_le_pow_right (by positivity) (Nat.pow_le_pow_right (by omega) hσ)))
  calc Nat.card (WeightedSequenceRelations g Φ c U T) ≤ F.card * Φ.n := hcard
    _ ≤ S.card * g * g := Nat.mul_le_mul hF (scale_error_le_fourth_pow hΦ)
    _ ≤ (2 ^ (g + 1) + 1) ^ (g + 1) ^ (g + 1) * g * g := Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hS)
    _ ≤ G^[3] g := period_series_relation hG g

theorem alg_of_size_of_bounded_root (hΦ : Φ.homogeneous_chart_data g c U T) (j : γ) :
    Alg_102 g (combine_selected_coordinates c U ξ T) (algebraMap k K (c j)) := by
  obtain ⟨H, h_ne_zero_173, h_loc_24104, h_mem_1351⟩ := hΦ.2.2.2.2.2.1 j
  refine ⟨rename (Option.map Sum.inl) H, fun h => h_ne_zero_173 (rename_injective _ (Option.map_injective Sum.inl_injective)
    (by rw [h, map_zero])), (bombieri_lang_height_conjecture_holds_1 (Option U) (Option (U ⊕ T)) g g H 0).2.2.2.2.2.2.2.2.2.1 h_loc_24104 _, ?_⟩
  rw [aeval_rename]
  have e : ((fun o : Option (U ⊕ T) => o.elim (algebraMap k K (c j)) (combine_selected_coordinates c U ξ T)) ∘ Option.map Sum.inl) =
      algebraMap k K ∘ fun o : Option U => o.elim (c j) fun j : U => c j := by
    funext o
    cases o <;> rfl
  rw [e, aeval_algebraMap_apply, h_mem_1351, map_zero]

theorem alg_of_size_coordinate_3 (hΦ : Φ.homogeneous_chart_data g c U T) (l : Fin (r + 1)) :
    Alg_102 g (combine_selected_coordinates c U ξ T) (ξ l) :=
  (hΦ.2.2.2.2.2.2 l).1

theorem selected_ratio_size (hL : Pol_100.EquivariantRadialContraction G) (hG : Num_100 G) (hΦ : Φ.homogeneous_chart_data g c U T) {b : Fin (r + 1)} (hb : ξ b ≠ 0)
    (β : Fin (r + 1) → Bool) (l : Fin (r + 1)) :
    Alg_102 (G^[2] g) (combine_selected_coordinates c U ξ T) (ξ l / ξ b) ∧
      Alg_102 (G^[2] g) (combine_selected_coordinates c U ξ T) (thr_101 ξ b β l) := by
  obtain ⟨-, h_loc_22492, -⟩ := hL
  let E : FinitelyIndexedField := { K := K, τ := U ⊕ T, y := combine_selected_coordinates c U ξ T, indep := hΦ.2.2.2.2.1 }
  have hw : ∀ l, Alg_102 (G g) E.y (ξ l) := fun l => alg_111 (hG.le_iterate_of_growth 1 g) (hΦ.2.2.2.2.2.2 l).1
  have h2 : 2 ≤ G g := by have := hG.add_two_le_majorant_1 g; omega
  obtain ⟨tangent_size_one_of_height_axioms, rat_norm_inv_two_le_one⟩ := quotient_size_coordinate_ratio hb β l h2
  exact ⟨(h_loc_22492 E (G g) (Fin (r + 1))).1 ξ _ hw tangent_size_one_of_height_axioms, (h_loc_22492 E (G g) (Fin (r + 1))).1 ξ _ hw rat_norm_inv_two_le_one⟩

theorem inverse_and_product_size_bound (hL : Pol_100.EquivariantRadialContraction G) (hG : Num_100 G) (hΦ : Φ.homogeneous_chart_data g c U T) {m : ℕ} (hm : g ≤ m)
    {u : K} (hu : Alg_102 m (combine_selected_coordinates c U ξ T) u) (i : Fin Φ.n) :
    Alg_102 (G^[3] m) (combine_selected_coordinates c U ξ T) u⁻¹ ∧ Alg_102 (G^[3] m) (combine_selected_coordinates c U ξ T) (Φ.D i u / u) := by
  haveI := rational_scalar_tower (k := k) (K := K)
  obtain ⟨h_mem_1466, -, -, -, -, -, -, h_loc_4808, -⟩ := hL
  let E : FinitelyIndexedField := { K := K, τ := U ⊕ T, y := combine_selected_coordinates c U ξ T, indep := hΦ.2.2.2.2.1 }
  have hcard : Fintype.card E.τ ≤ m := (chart_card_sum_le_genus hΦ).trans hm
  have hinv : Alg_102 (G m) E.y u⁻¹ := (h_mem_1466 E m u u hu hu).2.2.2.1
  have hD : Alg_102 (G m) E.y (Φ.D i u) :=
    h_loc_4808 E m ((Φ.D i).restrictScalars ℚ) u ⟨hcard, hcard, combined_coordinate_derivative_size hΦ i hm⟩ hu
  have hq : Alg_102 (G (G m)) E.y (Φ.D i u / u) := by
    rw [div_eq_mul_inv]
    exact (h_mem_1466 E (G m) _ _ hD hinv).2.1
  exact ⟨alg_111 (hG.iterate_le_size_add_mul (i := 1) (j := 3) (by norm_num) le_rfl) hinv,
    alg_111 (hG.iterate_le_size_add_mul (i := 2) (j := 3) (by norm_num) le_rfl) hq⟩

theorem generating_point_size_bound (hL : Pol_100.EquivariantRadialContraction G) (hG : Num_100 G) (hΦ : Φ.homogeneous_chart_data g c U T) {m : ℕ} (hm : g ≤ m)
    (y : Fin Φ.n → K) (hy : ∀ i, Alg_102 m (combine_selected_coordinates c U ξ T) (y i)) :
    Alg_102 (G^[5] m) (combine_selected_coordinates c U ξ T) (eva_106 Φ y) := by
  have h_loc_576 : ∀ a t, Alg_102 (G^[3] m) (combine_selected_coordinates c U ξ T) (Φ.D t (y a) / y a) := fun a t =>
    (inverse_and_product_size_bound hL hG hΦ hm (hy a) t).2
  obtain ⟨-, h_loc_22492, -⟩ := hL
  let E : FinitelyIndexedField := { K := K, τ := U ⊕ T, y := combine_selected_coordinates c U ξ T, indep := hΦ.2.2.2.2.1 }
  have hn : Fintype.card (Fin Φ.n) ≤ G^[3] m := by
    rw [Fintype.card_fin]
    exact ((scale_error_le_fourth_pow hΦ).trans hm).trans (hG.le_iterate_of_growth 3 m)
  have h := (h_loc_22492 E (G^[3] m) (Fin Φ.n)).2 (Matrix.of fun a t => Φ.D t (y a) / y a) hn fun a t => h_loc_576 a t
  rw [← Function.iterate_succ_apply' G 3 m] at h
  exact alg_111 (hG.iterate_le_size_add_mul (by norm_num) le_rfl) h

end Corollaries_1.LogCotangent_1.growth_duality_lift
