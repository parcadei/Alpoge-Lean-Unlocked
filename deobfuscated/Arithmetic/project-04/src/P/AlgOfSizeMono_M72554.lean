module
public import P.EffectiveFormBoundMono_M78351

@[expose] public section

noncomputable section
namespace w_arith.V.EffectiveForm_1.Pol_100.PolynomialDescent_2
open MvPolynomial

variable {G : ℕ → ℕ}

theorem add_two_sq_le_window (hG : Num_100 G) (b : ℕ) : (b + 2) ^ 2 ≤ G b :=
  (Nat.pow_le_pow_right (by omega) (by omega)).trans (hG.2 b)

theorem prime_power_window_bounds_1 (hG : Num_100 G) (b : ℕ) : b ≤ G b := by
  nlinarith [add_two_sq_le_window hG b]

theorem le_iterate_of_prime_power_window_3 (hG : Num_100 G) (k b : ℕ) : b ≤ G^[k] b := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply']; exact ih.trans (prime_power_window_bounds_1 hG _)

theorem iterate_mono_of_prime_power_window_1 (hG : Num_100 G) {i j : ℕ} (h : i ≤ j) (b : ℕ) :
    G^[i] b ≤ G^[j] b := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
  rw [add_comm, Function.iterate_add_apply]
  exact le_iterate_of_prime_power_window_3 hG k _

theorem alg_111 {τ K : Type} [CommRing K] {y : τ → K} {x : K} {g g' : ℕ} (h : g ≤ g')
    (hx : Alg_102 g y x) : Alg_102 g' y x :=
  let ⟨H, h_ne_zero_173, h_loc_24104, hH⟩ := hx
  ⟨H, h_ne_zero_173, effective_form_bound_mono h h_loc_24104, hH⟩

theorem is_algebraic_adjoin_of_alg_of_size {τ K : Type} [Field K] [CharZero K] {y : τ → K}
    (hy : AlgebraicIndependent ℚ y) {g : ℕ} {x : K} (hx : Alg_102 g y x) :
    IsAlgebraic (Algebra.adjoin ℚ (Set.range y)) x := by
  obtain ⟨H, h_ne_zero_173, -, hH⟩ := hx
  refine not_not.mp fun h => h_ne_zero_173 ?_
  have hind := (hy.option_iff_transcendental x).mpr h
  refine map_injective (algebraMap ℤ ℚ) (RingHom.injective_int _) (hind ?_)
  rw [aeval_map_algebraMap, map_zero, map_zero]
  exact hH

theorem not_algebraic_independent_option {ι K : Type} [Field K] [CharZero K] {y : ι → K} {x : K}
    (hx : IsAlgebraic (Algebra.adjoin ℚ (Set.range y)) x) :
    ¬ AlgebraicIndependent ℚ (fun o : Option ι => o.elim x y) := fun h =>
  (AlgebraicIndependent.option_iff.mp h).2 hx

theorem exists_independent_partition {τ γ K : Type} [Field K] [CharZero K] (y : τ → K) (c : γ → K) :
    ∃ Y₂ J : Set K, Y₂ ⊆ Set.range y ∧ J ⊆ Set.range c ∪ Y₂ ∧
      AlgebraicIndependent (gen c) (Subtype.val : Y₂ → K) ∧
      AlgebraicIndependent ℚ (Subtype.val : J → K) ∧
      ∀ x : K, IsAlgebraic (Algebra.adjoin ℚ (Set.range y)) x →
        IsAlgebraic (Algebra.adjoin ℚ J) x := by
  obtain ⟨Y₂, h_loc_1239⟩ := (AlgebraicIndependent.matroid (gen c) K).exists_isBasis (Set.range y)
  obtain ⟨J, blo_104⟩ := (AlgebraicIndependent.matroid ℚ K).exists_isBasis (Set.range c ∪ Y₂)
  have h_loc_19738 := AlgebraicIndependent.matroid_isBasis_iff.mp h_loc_1239
  have hJ' := AlgebraicIndependent.matroid_isBasis_iff.mp blo_104
  refine ⟨Y₂, J, h_loc_19738.2.1, hJ'.2.1, h_loc_19738.1, hJ'.1, fun x hx =>
    IsAlgebraic.adjoin_of_forall_isAlgebraic (R := ℚ) (S := K) (t := J) ?_ hx⟩
  rintro _ ⟨⟨i, rfl⟩, -⟩
  rw [AlgebraicIndependent.isAlgebraic_adjoin_iff_of_matroid_isBasis blo_104]
  have h1 : IsAlgebraic (IntermediateField.adjoin (gen c) Y₂) (y i) :=
    IntermediateField.isAlgebraic_adjoin_iff.mpr (h_loc_19738.2.2 _ ⟨i, rfl⟩)
  have h2 : IsAlgebraic ((IntermediateField.adjoin (gen c) Y₂).restrictScalars ℚ) (y i) := h1
  rw [IntermediateField.adjoin_adjoin_left] at h2
  exact IntermediateField.isAlgebraic_adjoin_iff.mp h2

theorem mem_span_of_coeff_vanishing_1 {K : Type} [Field K] [CharZero K] {L F : IntermediateField ℚ K}
    (h : L ≤ F) {s : Set K} {x : K} (hx : x ∈ Submodule.span L s) : x ∈ Submodule.span F s := by
  induction hx using Submodule.span_induction with
  | mem x hx => exact Submodule.subset_span hx
  | zero => exact zero_mem _
  | add x y _ _ hx hy => exact add_mem hx hy
  | smul a x _ hx => exact Submodule.smul_mem _ (⟨a, h a.2⟩ : F) hx

theorem bounded_algebraic_coordinates (hG : Num_100 G) (h_loc_22492 : is_adapted_family G) (h_loc_1261 : linear_system_solution_quot_size_bound G)
    (E : FinitelyIndexedField) {g e : ℕ} {γ ι B Y : Type} [Fintype ι] (c : γ → E.K)
    (hc : ∀ i, Alg_102 g E.y (c i)) (has_independent_restrictions : g ≤ e) (hι : Fintype.card ι ≤ e) (y₂ : Y → E.K)
    (hy₂ : AlgebraicIndependent (gen c) y₂) (R : Option ι → B → MvPolynomial (Y ⊕ γ) ℤ)
    (hR : ∀ k b, Bounded_1 e (R k b)) (a : ι → E.K) (ha : ∀ j, a j ∈ gen c)
    (hme_100 : ∀ b, aeval (Sum.elim y₂ c) (R none b) =
      ∑ j, a j * aeval (Sum.elim y₂ c) (R (some j) b)) :
    ∃ a' : ι → E.K, (∀ j, a' j ∈ gen c ∧ Alg_102 (G (G e)) E.y (a' j)) ∧
      ∀ b, aeval (Sum.elim y₂ c) (R none b) =
        ∑ j, a' j * aeval (Sum.elim y₂ c) (R (some j) b) := by
  classical
  let extension_set_of_finset : γ → gen c := fun i => ⟨c i, IntermediateField.subset_adjoin ℚ _ ⟨i, rfl⟩⟩
  let ψ : MvPolynomial γ ℤ →+* gen c := aeval (R := ℤ) extension_set_of_finset
  let f : MvPolynomial (Y ⊕ γ) ℤ → (Y →₀ ℕ) → E.K := fun P m =>
    (ψ ((sumAlgEquiv ℤ Y γ P).coeff m) : E.K)
  have hf : ∀ P m, f P m = aeval c ((sumAlgEquiv ℤ Y γ P).coeff m) := fun P m => by
    change algebraMap (gen c) E.K (aeval extension_set_of_finset _) = _
    rw [← aeval_algebraMap_apply]
    rfl
  have exi_115 : ∀ P, aeval y₂ (map ψ (sumAlgEquiv ℤ Y γ P)) = aeval (Sum.elim y₂ c) P := fun P => by
    rw [aeval_sum_alg_equiv_1]
    rfl
  have key : ∀ a : ι → E.K, (∀ j, a j ∈ gen c) → ∀ b,
      (aeval (Sum.elim y₂ c) (R none b) = ∑ j, a j * aeval (Sum.elim y₂ c) (R (some j) b) ↔
        ∀ m, f (R none b) m = ∑ j, a j * f (R (some j) b) m) := by
    intro a ha b
    let galois_integral_label : ι → gen c := fun j => ⟨a j, ha j⟩
    let Φ := map ψ (sumAlgEquiv ℤ Y γ (R none b)) -
      ∑ j, C (galois_integral_label j) * map ψ (sumAlgEquiv ℤ Y γ (R (some j) b))
    have h1 : aeval y₂ Φ = aeval (Sum.elim y₂ c) (R none b) -
        ∑ j, a j * aeval (Sum.elim y₂ c) (R (some j) b) := by
      simp [Φ, exi_115, galois_integral_label]
    have h2 : ∀ m, ((Φ.coeff m : gen c) : E.K) =
        f (R none b) m - ∑ j, a j * f (R (some j) b) m := by
      intro m
      simp [Φ, f, galois_integral_label, coeff_map]
    rw [← sub_eq_zero, ← h1]
    constructor
    · intro h m
      have hΦ : Φ = 0 := hy₂ (by rw [h, map_zero])
      rw [← sub_eq_zero, ← h2, hΦ]
      simp
    · intro h
      have hΦ : Φ = 0 := by
        ext m
        have := h2 m
        rw [h m, sub_self] at this
        exact_mod_cast this
      rw [hΦ, map_zero]
  have hentry : ∀ k b m, f (R k b) m ∈ gen c ∧ Alg_102 (G e) E.y (f (R k b) m) := fun k b m =>
    ⟨SetLike.coe_mem _, (h_loc_22492 E e γ).1 c _ (fun l => alg_111 has_independent_restrictions (hc l))
      ⟨_, 1, bounded_sum_equiv_coeff_2 (hR k b) m, effective_form_bound_mono (Nat.zero_le _) bounded_of_variable_or_constant,
        by simp, by rw [hf]; simp⟩⟩
  obtain ⟨a', ha', h_loc_10622⟩ := h_loc_1261 E (G e) (gen c) (B × (Y →₀ ℕ)) ι
    (fun p j => f (R (some j) p.1) p.2) (fun p => f (R none p.1) p.2)
    (hι.trans (prime_power_window_bounds_1 hG e)) (fun p => ⟨hentry _ _ _, fun j => hentry _ _ _⟩)
    ⟨a, fun p => by rw [(key a ha p.1).mp (hme_100 p.1) p.2]; simp [mul_comm]⟩
  refine ⟨a', ha', fun b => (key a' (fun j => (ha' j).1) b).mpr fun m => ?_⟩
  rw [← h_loc_10622 (b, m)]
  simp [mul_comm]

end w_arith.V.EffectiveForm_1.Pol_100.PolynomialDescent_2
