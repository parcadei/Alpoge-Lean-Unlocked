import P.ContDiffClmApplyOfContDiff_M44430

namespace NumberFieldPolynomials_6

open NumberFieldPolynomials_2 MvPolynomial NumberField Height Module Function Set

variable {ι ι' σ B B' Z R F : Type} [DecidableEq B] [DecidableEq B'] [CommRing R] [CommRing F] [Algebra R F]

omit [Algebra R F] in
private theorem weighted_homogeneous_substitution_1 {M M' : Type} [AddCommMonoid M] [AddCommMonoid M'] {w : ι → M} {w' : ι' → M'}
    (T : M →+ M') (g : R →+* F) {h : ι → MvPolynomial ι' F} (hh : ∀ l, (h l).IsWeightedHomogeneous w' (T (w l)))
    {G : MvPolynomial ι R} {k : M} (hG : G.IsWeightedHomogeneous w k) :
    (eval₂ (C.comp g) h G).IsWeightedHomogeneous w' (T k) := by
  refine IsWeightedHomogeneous.sum _ _ _ fun d hd => ?_
  rw [← hG (mem_support_iff.1 hd), Finsupp.weight_apply, Finsupp.sum, map_sum]
  refine IsWeightedHomogeneous.C_mul (IsWeightedHomogeneous.prod _ _ _ fun l _ => ?_) _
  rw [map_nsmul]
  exact (hh l).pow _

theorem projective_point_field_condition_mono_1 {β : ι → B} {m n : ℕ} {G : MvPolynomial ι ℤ} (h : projective_point_field_condition β m G) (hn : m ≤ n) : projective_point_field_condition β n G :=
  ⟨h.1, h.2.1.trans hn, fun α => (h.2.2 α).trans hn⟩

theorem block_polynomial_condition.rename [Fintype B] {β : ι → B} {β' : ι' → B'} {φ : ι → ι'} (ψ : B → B') (hφ : ∀ l, β' (φ l) = ψ (β l))
    {G : MvPolynomial ι R} (h : block_polynomial_condition β G) : block_polynomial_condition β' (rename φ G) := by
  obtain ⟨k, hk⟩ := h
  let T : (B → ℕ) →ₗ[ℕ] B' → ℕ := Fintype.linearCombination ℕ fun b => Pi.single (ψ b) 1
  refine ⟨T k, ?_⟩
  rw [rename_eq_aeval, aeval_def, algebraMap_eq]
  refine weighted_homogeneous_substitution_1 T.toAddMonoidHom (RingHom.id R) (fun l => ?_) hk
  rw [show T.toAddMonoidHom (Pi.single (β l) 1) = Pi.single (β' (φ l)) 1 by simp [T, hφ]]
  exact isWeightedHomogeneous_X R _ (φ l)

omit [Algebra R F] in
theorem block_polynomial_condition.map {β : ι → B} (φ : R →+* F) {G : MvPolynomial ι R} (h : block_polynomial_condition β G) : block_polynomial_condition β (map φ G) := by
  obtain ⟨k, hk⟩ := h
  refine ⟨k, fun d hd => hk fun e => hd ?_⟩
  rw [coeff_map, e, map_zero]

theorem single_block_iff_homogeneous {G : MvPolynomial ι R} : block_polynomial_condition (fun _ => ()) G ↔ ∃ k, G.IsHomogeneous k := by
  have key (d : ι →₀ ℕ) : Finsupp.weight (fun _ => (Pi.single () 1 : Unit → ℕ)) d () = Finsupp.weight 1 d := by
    simp [Finsupp.weight_apply, Finsupp.sum]
  refine ⟨fun ⟨k, hk⟩ => ⟨k (), fun d hd => ?_⟩, fun ⟨k, hk⟩ => ⟨fun _ => k, fun d hd => funext fun _ => ?_⟩⟩
  · rw [← key, hk hd]
  · exact (key d).trans (hk hd)

theorem mul_108 [Fintype B] {β : ι → B} {β' : ι' → B'} {φ : ι → ι'} (ψ : B → B') (hφ : ∀ l, β' (φ l) = ψ (β l))
    (hi : Injective φ) {n : ℕ} {G : MvPolynomial ι ℤ} (h : projective_point_field_condition β n G) : projective_point_field_condition β' n (rename φ G) := by
  refine ⟨block_polynomial_condition.rename ψ hφ h.1, (totalDegree_rename_le φ G).trans h.2.1, fun α => ?_⟩
  by_cases e : ∃ u : ι →₀ ℕ, u.mapDomain φ = α
  · obtain ⟨u, rfl⟩ := e
    rw [coeff_rename_mapDomain φ hi]
    exact h.2.2 u
  · rw [coeff_rename_eq_zero φ G α fun u hu => absurd ⟨u, hu⟩ e]
    exact Nat.zero_le n

private theorem directional_eval_const [Fintype ι] (x w : ι → F) (c : R) : finsum_over_fiber_eq_base_add_ite x w (C c) = 0 := by
  simp [finsum_over_fiber_eq_base_add_ite]

private theorem fiber_sum_add [Fintype ι] (x w : ι → F) (p q : MvPolynomial ι R) :
    finsum_over_fiber_eq_base_add_ite x w (p + q) = finsum_over_fiber_eq_base_add_ite x w p + finsum_over_fiber_eq_base_add_ite x w q := by
  simp [finsum_over_fiber_eq_base_add_ite, mul_add, Finset.sum_add_distrib]

private theorem matrix_valuation_mul_map [Fintype ι] (x w : ι → F) (p q : MvPolynomial ι R) :
    finsum_over_fiber_eq_base_add_ite x w (p * q) = aeval x p * finsum_over_fiber_eq_base_add_ite x w q + aeval x q * finsum_over_fiber_eq_base_add_ite x w p := by
  simp only [finsum_over_fiber_eq_base_add_ite, Derivation.leibniz, smul_eq_mul, map_add, map_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun l _ => by ring

private theorem fiber_sum_variable [Fintype ι] (x w : ι → F) (l : ι) : finsum_over_fiber_eq_base_add_ite x w (X l : MvPolynomial ι R) = w l := by
  classical
  simp [finsum_over_fiber_eq_base_add_ite, pderiv_X, Pi.single_apply, apply_ite (aeval x)]

theorem fiber_eval_rename [Fintype ι] [Fintype ι'] (φ : ι → ι') (x w : ι' → F) (G : MvPolynomial ι R) :
    finsum_over_fiber_eq_base_add_ite x w (rename φ G) = finsum_over_fiber_eq_base_add_ite (x ∘ φ) (w ∘ φ) G := by
  induction G using MvPolynomial.induction_on with
  | C c => rw [rename_C, directional_eval_const, directional_eval_const]
  | add p q hp hq => rw [map_add, fiber_sum_add, fiber_sum_add, hp, hq]
  | mul_X p l hp => simp [matrix_valuation_mul_map, fiber_sum_variable, hp, aeval_rename]

theorem aeval_partial_specialization (z : Z → F) (x : ι → F) (G : MvPolynomial (Z ⊕ ι) ℤ) :
    aeval x (exists_nearby_value_with_bounded_finset z G) = aeval (Sum.elim z x) G := by
  induction G using MvPolynomial.induction_on with
  | C c => simp [exists_nearby_value_with_bounded_finset]
  | add p q hp hq => simpa [exists_nearby_value_with_bounded_finset] using congrArg₂ (· + ·) hp hq
  | mul_X p l hp =>
    unfold exists_nearby_value_with_bounded_finset at hp ⊢
    rw [map_mul, map_mul, map_mul, hp]
    cases l <;> simp

theorem fiber_evaluation_identity [Fintype Z] [Fintype ι] (z : Z → F) (x w : ι → F) (G : MvPolynomial (Z ⊕ ι) ℤ) :
    finsum_over_fiber_eq_base_add_ite x w (exists_nearby_value_with_bounded_finset z G) = finsum_over_fiber_eq_base_add_ite (Sum.elim z x) (Sum.elim 0 w) G := by
  induction G using MvPolynomial.induction_on with
  | C c => rw [exists_nearby_value_with_bounded_finset, aeval_C, MvPolynomial.algebraMap_apply, directional_eval_const, directional_eval_const]
  | add p q hp hq =>
    unfold exists_nearby_value_with_bounded_finset at hp hq ⊢
    rw [map_add, fiber_sum_add, fiber_sum_add, hp, hq]
  | mul_X p l hp =>
    have e := aeval_partial_specialization z x p
    unfold exists_nearby_value_with_bounded_finset at hp e ⊢
    rw [map_mul, matrix_valuation_mul_map, matrix_valuation_mul_map, hp, e, fiber_sum_variable, aeval_X]
    cases l <;> simp [directional_eval_const, fiber_sum_variable]

theorem specialization_total_degree_le_1 (z : Z → F) (G : MvPolynomial (Z ⊕ ι) ℤ) : (exists_nearby_value_with_bounded_finset z G).totalDegree ≤ G.totalDegree := by
  rw [exists_nearby_value_with_bounded_finset, aeval_def, eval₂_eq]
  refine totalDegree_finsetSum_le fun d hd => (totalDegree_mul _ _).trans ?_
  rw [MvPolynomial.algebraMap_apply, totalDegree_C, zero_add]
  refine (totalDegree_finsetProd _ _).trans (le_trans (Finset.sum_le_sum fun l _ => ?_) (le_totalDegree hd))
  refine (totalDegree_pow _ _).trans (mul_le_of_le_one_right' ?_)
  cases l with
  | inl i => simp
  | inr i => exact (isHomogeneous_X F i).totalDegree_le

theorem block_polynomial_condition.exists_nearby_value_with_bounded_finset {r : ℕ} (z : Z → F) {G : MvPolynomial (Z ⊕ Fin r × ι) ℤ} (h : block_polynomial_condition bal_100 G) :
    block_polynomial_condition Prod.fst (exists_nearby_value_with_bounded_finset z G) := by
  obtain ⟨k, hk⟩ := h
  let T : (Option (Fin r) → ℕ) →+ Fin r → ℕ := (LinearMap.funLeft ℕ ℕ some).toAddMonoidHom
  refine ⟨T k, ?_⟩
  rw [NumberFieldPolynomials_6.exists_nearby_value_with_bounded_finset, aeval_def, Subsingleton.elim (algebraMap ℤ _) (C.comp (Int.castRingHom F))]
  refine weighted_homogeneous_substitution_1 T (Int.castRingHom F) (fun l => ?_) hk
  cases l with
  | inl i =>
    rw [show T (Pi.single (bal_100 (.inl i : Z ⊕ Fin r × ι)) 1) = 0 from
      funext fun j => by simp [T, bal_100, LinearMap.funLeft_apply]]
    exact isWeightedHomogeneous_C _ (z i)
  | inr v =>
    rw [show T (Pi.single (bal_100 (.inr v : Z ⊕ Fin r × ι)) 1) = Pi.single v.1 1 from
      funext fun j => by simp [T, bal_100, LinearMap.funLeft_apply, Pi.single_apply]]
    exact isWeightedHomogeneous_X F _ v

end NumberFieldPolynomials_6
