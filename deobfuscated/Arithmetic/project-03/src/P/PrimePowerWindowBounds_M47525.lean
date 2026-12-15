module
public import P.JacobianSystem_M69832
public import P.SmoothHomogeneousFamily_M54617
public import P.BombieriLangHeightConjectureHolds_M88644

@[expose] public section

noncomputable section

namespace w_arith.AbelianHeights_1.PolynomialRelations_11

open MvPolynomial w_arith.V.EffectiveForm_1 w_arith.number_field_absolute_value_condition_33 w_arith.number_field_valuation_condition_1 w_arith.AnalyticHypotheses w_arith.AbelianHeights_1 Fintype
open scoped Nat

variable {g : ℕ}

private theorem alg_of_size_mono {τ K : Type} [CommRing K] {y : τ → K} {x : K} {a b : ℕ} (hab : a ≤ b)
    (h : Alg_102 a y x) : Alg_102 b y x := by
  obtain ⟨P, hP, hb, hx⟩ := h
  exact ⟨P, hP, (bombieri_lang_height_conjecture_holds_1 (Option τ) (Option τ) a b P P).1 hab hb, hx⟩

private theorem prime_power_window_bounds_1 {G : ℕ → ℕ} (hG : Num_100 G) (b : ℕ) : b ≤ G b :=
  le_trans (by omega) ((Nat.le_self_pow (by omega) (b + 2)).trans (hG.2 b))

private theorem le_iterate_of_prime_power_window_3 {G : ℕ → ℕ} (hG : Num_100 G) (b : ℕ) : ∀ n, b ≤ G^[n] b
  | 0 => le_rfl
  | n + 1 => by
    rw [Function.iterate_succ_apply']
    exact (le_iterate_of_prime_power_window_3 hG b n).trans (prime_power_window_bounds_1 hG _)

private theorem iterate_mono_of_prime_power_window_1 {G : ℕ → ℕ} (hG : Num_100 G) {i j : ℕ} (hij : i ≤ j) (b : ℕ) :
    G^[i] b ≤ G^[j] b := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hij
  rw [Function.iterate_add_apply]
  exact (hG.1.iterate i) (le_iterate_of_prime_power_window_3 hG b k)

private theorem aeval_int_mem_subring {K ι : Type} [CommRing K] (S : Subring K) (v : ι → K) (wed_100 : ∀ l, v l ∈ S)
    (P : MvPolynomial ι ℤ) : aeval v P ∈ S := by
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp only [map_add]; exact S.add_mem hp hq
  | mul_X p l hp => simpa using S.mul_mem hp (wed_100 l)

theorem polynomial_generators_lift {R K Λ ι κ : Type} [CommRing R] [Field K] [CharZero K] [Algebra R K] [Fintype Λ] [Fintype ι] [Fintype κ]
    (hinj : Function.Injective (algebraMap R K)) (w : Λ → R)
    (hw : Function.Surjective (aeval w : MvPolynomial Λ ℤ →ₐ[ℤ] R)) (y : ι → K) (hy : ∀ a, y a ≠ 0)
    {G : ℕ → ℕ} (hG : Num_100 G) (hA : polynomial_growth_condition_2 G) {s : ℕ}
    (log_height_le_of_size_bound : weighted_tuple_condition_1 s (Sum.elim (fun l => algebraMap R K (w l)) y)) (hκ : Fintype.card κ ≤ s)
    (H : κ → MvPolynomial Λ ℤ) (hH : ∀ i, Bounded_1 s (H i)) (h_ne_zero_173 : ∀ i, aeval w (H i) ≠ 0)
    {N : ℕ} (lie_103 : 0 < N) (hN : (G^[10] s)! ∣ N) (D : κ → R) (hD : ∀ i, D i = (N : R) * aeval w (H i))
    (hV : polynomial_specialization_condition_14 G) [LinearOrder ι] (hg : ∀ i, coordinate_tuple_condition_2 (localization_relation_of_weighted_sum_eq_zero K (D i)) y)
    (eval2_smul_of_is_homogeneous : ∀ i, coordinate_tuple_condition_1 (localization_relation_of_weighted_sum_eq_zero K (D i)) y) (i : κ) (B' : Type) [CommRing B'] [Algebra (localization_relation_of_weighted_sum_eq_zero K (D i)) B']
    (q m : ℕ) (hm : G^[20] s ≤ m) :
    curve_open_pair_data.witt_growth_condition (curve_open_pair_data.tensor_mul_var (RingHom.ker (aeval (R := localization_relation_of_weighted_sum_eq_zero K (D i)) y)) (Unit →₀ B'))
      (curve_open_pair_data.tensor_degree_filtration (RingHom.ker (aeval (R := localization_relation_of_weighted_sum_eq_zero K (D i)) y)) (Unit →₀ B')) q m := by
  classical
  obtain ⟨τ, _, y₀, hind, hτ, h_mem_1912, hsize⟩ := log_height_le_of_size_bound
  set E : FinitelyIndexedField := FinitelyIndexedField.mk K τ y₀ hind with hE
  set h : K := algebraMap R K (aeval w (H i)) with hh
  let w' : Option Λ → K := fun o => o.elim h⁻¹ fun l => algebraMap R K (w l)
  have is_unit_of_matrix_base_change : ∀ P : MvPolynomial Λ ℤ, algebraMap R K (aeval w P) = aeval (fun l => algebraMap R K (w l)) P := by
    intro P
    induction P using MvPolynomial.induction_on <;> simp_all
  have log_height_linear_family : h ≠ 0 := (map_ne_zero_iff _ hinj).2 (h_ne_zero_173 i)
  have hd : algebraMap R K (D i) = (N : K) * h := by rw [hD i, map_mul, map_natCast]
  have hsub : (localization_relation_of_weighted_sum_eq_zero K (D i)).toSubring = generated_subring_at_level N w' := by
    apply le_antisymm
    · change (Algebra.adjoin R {(algebraMap R K (D i))⁻¹}).toSubring ≤ _
      rw [Algebra.adjoin_eq_ring_closure, Subring.closure_le]
      rintro x (⟨r, rfl⟩ | hx)
      · obtain ⟨P, rfl⟩ := hw r
        rw [is_unit_of_matrix_base_change]
        exact aeval_int_mem_subring _ _
          (fun l => Subring.subset_closure (Set.mem_insert_of_mem _
            (show algebraMap R K (w l) ∈ Set.range w' from ⟨some l, rfl⟩))) P
      · rw [Set.mem_singleton_iff] at hx
        rw [hx, hd, mul_inv]
        exact Subring.mul_mem _ (Subring.subset_closure (Set.mem_insert _ _))
          (Subring.subset_closure (Set.mem_insert_of_mem _ (show h⁻¹ ∈ Set.range w' from ⟨none, rfl⟩)))
    · rw [generated_subring_at_level, Subring.closure_le]
      rintro x (rfl | ⟨o, rfl⟩)
      · have hx : (N : K)⁻¹ = h * (algebraMap R K (D i))⁻¹ := by
          rw [hd]
          field_simp
        rw [SetLike.mem_coe, Subalgebra.mem_toSubring, hx]
        exact Subalgebra.mul_mem _ (Subalgebra.algebraMap_mem _ _) (Algebra.subset_adjoin rfl)
      · rw [SetLike.mem_coe, Subalgebra.mem_toSubring]
        cases o with
        | none =>
          have hx : h⁻¹ = (N : K) * (algebraMap R K (D i))⁻¹ := by
            rw [hd, mul_inv, ← mul_assoc, mul_inv_cancel₀ (Nat.cast_ne_zero.2 lie_103.ne'), one_mul]
          change h⁻¹ ∈ _
          rw [hx]
          exact Subalgebra.mul_mem _ (Subalgebra.natCast_mem _ N) (Algebra.subset_adjoin rfl)
        | some l => exact Subalgebra.algebraMap_mem _ (w l)
  have hs1 : s + 1 ≤ G s := le_trans (by omega) ((Nat.le_self_pow (by omega) (s + 2)).trans (hG.2 s))
  have hcard := h_mem_1912
  rw [Fintype.card_sum] at hcard
  have hw' : E.Inv_100 (G s) w' := by
    refine ⟨hτ.trans (prime_power_window_bounds_1 hG s), ?_, fun o => ?_⟩
    · rw [Fintype.card_option]
      omega
    · cases o with
      | none =>
        refine (hA.1.1.2.1 E s Λ).1 (fun l => algebraMap R K (w l)) h⁻¹ (fun l => hsize (.inl l))
          ⟨1, H i, ?_, hH i, ?_, ?_⟩
        · simpa using (bombieri_lang_height_conjecture_holds_1 Λ Λ s s 0 0).2.2.2.1 1 (by simp [Nat.one_le_two_pow])
        · rw [← is_unit_of_matrix_base_change]
          exact log_height_linear_family
        · rw [← is_unit_of_matrix_base_change, map_one, ← hh, mul_inv_cancel₀ log_height_linear_family]
      | some l => exact alg_of_size_mono (prime_power_window_bounds_1 hG s) (hsize (.inl l))
  have hy' : E.Inv_100 (G s) y :=
    ⟨hτ.trans (prime_power_window_bounds_1 hG s), by omega, fun a => alg_of_size_mono (prime_power_window_bounds_1 hG s) (hsize (.inr a))⟩
  have h_loc_18399 : (G (G s))! ∣ N :=
    (Nat.factorial_dvd_factorial (iterate_mono_of_prime_power_window_1 hG (by norm_num : 2 ≤ 10) s)).trans hN
  have key : ∀ T : Subring K, T = generated_subring_at_level N w' →
      (∀ F ∈ RingHom.ker (aeval (R := T) y), ∀ m, homogeneousComponent m F ∈ RingHom.ker (aeval (R := T) y)) →
      (∀ a, Module.Flat T (Localization.Away (Ideal.Quotient.mk (RingHom.ker (aeval (R := T) y)) (X a)))) →
      ∀ (B' : Type) [CommRing B'] [Algebra T B'] (q m : ℕ), G (G s) ≤ m →
        curve_open_pair_data.witt_growth_condition (curve_open_pair_data.tensor_mul_var (RingHom.ker (aeval (R := T) y)) (Unit →₀ B'))
          (curve_open_pair_data.tensor_degree_filtration (RingHom.ker (aeval (R := T) y)) (Unit →₀ B')) q m := by
    rintro T rfl hhom exists_chain_preimage B' _ _ q m hm
    exact hV E (G s) (Option Λ) ι w' y N hw' hy' lie_103.ne' h_loc_18399 hhom exists_chain_preimage B' Unit q m hm
  exact key (localization_relation_of_weighted_sum_eq_zero K (D i)).toSubring hsub
    (fun F hF m => by
      rw [RingHom.mem_ker] at hF ⊢
      exact hg i F hF m)
    (fun c => flat_localization_away hy (hg i) c (eval2_smul_of_is_homogeneous i c)) B' q m
    ((iterate_mono_of_prime_power_window_1 hG (by norm_num : 2 ≤ 20) s).trans hm)

end w_arith.AbelianHeights_1.PolynomialRelations_11
